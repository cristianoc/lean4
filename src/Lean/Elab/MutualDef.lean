/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Elab.Deriving.Basic
public import Lean.Elab.PreDefinition.Main
import Lean.Elab.ErrorUtils
import Std.Sync.Mutex
public section
namespace Lean.Elab
open Lean.Parser.Term

open Language Internal.ErrorUtils

builtin_initialize
  registerTraceClass `Meta.instantiateMVars

-- TODO: this documentation is not shown
/--
Makes the bodies of definitions available to importing modules.

This only has an effect if both the module the definition is defined in and the importing module
have the module system enabled.
-/
@[builtin_doc]
builtin_initialize
  registerBuiltinAttribute {
    name := `expose
    descr := "(module system) Make bodies of definitions available to importing modules."
    add := fun _ _ _ => do
      -- Attribute will be filtered out by `MutualDef`
      throwError "Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def`"
  }

/--
Negates a previous `@[expose]` attribute. This is useful for declaring definitions that shouldn't.
be exposed in a section tagged `@[expose]`

This only has an effect if both the module the definition is defined in and the importing module
have the module system enabled.
-/
@[builtin_doc]
builtin_initialize
  registerBuiltinAttribute {
    name := `no_expose
    descr := "(module system) Negate previous `[expose]` attribute."
    add := fun _ _ _ => do
      -- Attribute will be filtered out by `MutualDef`
      throwError "Cannot add attribute `[no_expose]`: This attribute can only be added when declaring a `def`"
  }

/-- `DefView` plus header elaboration data and snapshot. -/
structure DefViewElabHeader extends DefView, DefViewElabHeaderData where
  /--
  Snapshot for incremental processing of top-level tactic block, if any.

  Invariant: if the bundle's `old?` is set, then the state *up to the start* of the tactic block is
  unchanged, i.e. reuse is possible.
  -/
  tacSnap? : Option (Language.SnapshotBundle Tactic.TacticParsedSnapshot)
  /--
  Snapshot for incremental processing of definition body.

  Invariant: if the bundle's `old?` is set, then elaboration of the body is guaranteed to result in
  the same elaboration result and state, i.e. reuse is possible.
  -/
  bodySnap? : Option (Language.SnapshotBundle (Option BodyProcessedSnapshot))
  deriving Inhabited

namespace Term
open Meta

private def checkModifiers (m₁ m₂ : Modifiers) : TermElabM Unit := do
  unless m₁.isUnsafe == m₂.isUnsafe do
    throwError "cannot mix unsafe and safe definitions"
  unless m₁.isNoncomputable == m₂.isNoncomputable do
    throwError "cannot mix computable and non-computable definitions"
  unless m₁.isPartial == m₂.isPartial do
    throwError "cannot mix partial and non-partial definitions"

private def checkKinds (k₁ k₂ : DefKind) : TermElabM Unit := do
  unless k₁.isExample == k₂.isExample do
    throwError "cannot mix examples and definitions" -- Reason: we should discard examples
  unless k₁.isTheorem == k₂.isTheorem do
    throwError "cannot mix theorems and definitions" -- Reason: we will eventually elaborate theorems in `Task`s.

private def check (prevHeaders : Array DefViewElabHeader) (newHeader : DefViewElabHeader) : TermElabM Unit := do
  if newHeader.kind.isTheorem && newHeader.modifiers.isUnsafe then
    throwError "'unsafe' theorems are not allowed"
  if newHeader.kind.isTheorem && newHeader.modifiers.isPartial then
    throwError "'partial' theorems are not allowed, 'partial' is a code generation directive"
  if newHeader.kind.isTheorem && newHeader.modifiers.isMeta then
    throwError "'meta' theorems are not allowed, 'meta' is a code generation directive"
  if newHeader.kind.isTheorem && newHeader.modifiers.isNoncomputable then
    throwError "'theorem' subsumes 'noncomputable', code is not generated for theorems"
  if newHeader.modifiers.isNoncomputable && newHeader.modifiers.isPartial then
    throwError "'noncomputable partial' is not allowed"
  if newHeader.modifiers.isPartial && newHeader.modifiers.isUnsafe then
    throwError "'unsafe' subsumes 'partial'"
  if h : 0 < prevHeaders.size then
    let firstHeader := prevHeaders[0]
    try
      unless newHeader.levelNames == firstHeader.levelNames do
        throwError "universe parameters mismatch"
      checkModifiers newHeader.modifiers firstHeader.modifiers
      checkKinds newHeader.kind firstHeader.kind
    catch
       | .error ref msg => throw (.error ref m!"invalid mutually recursive definitions, {msg}")
       | ex => throw ex
  else
    pure ()

/--
The error name for "failed to infer definition type" errors.

We cannot use `logNamedError` here because the error is logged later, after attempting to synthesize
metavariables, in `logUnassignedUsingErrorInfos`.
-/
def failedToInferDefTypeErrorName := `lean.inferDefTypeFailed

private def registerFailedToInferDefTypeInfo (type : Expr) (view : DefView) :
    TermElabM Unit :=
  let ref := view.type?.getD <| match view.kind with
    -- Use def name (or keyword if anonymous) as fallback location
    | .example  => view.ref[0]
    | .instance => view.ref[1]
    | _         => view.declId
  let msg := match view.kind with
    | .example  => m!"example"
    | .instance => if view.declId.getHeadInfo matches .original .. then
        m!"instance `{view.declId}`"
      else m!"instance"
    | .theorem  => m!"theorem `{view.declId}`"
    | _         => m!"definition `{view.declId}`"
  registerCustomErrorIfMVar type ref (m!"Failed to infer type of {msg}".tagWithErrorName failedToInferDefTypeErrorName)

/--
Return `some [b, c]` if the given `views` are representing a declaration of the form
```
opaque a b c : Nat
```
-/
private def isMultiConstant? (views : Array DefView) : Option (List Name) :=
  if views.size == 1 &&
     views[0]!.kind == .opaque &&
     views[0]!.binders.getArgs.size > 0 &&
     views[0]!.binders.getArgs.all (·.isIdent) then
    some (views[0]!.binders.getArgs.toList.map (·.getId))
  else
    none

/--
Return `some [a, b, c]` if the given `views` are representing a declaration of the form
```
example a b c : Nat := ...
```
-/
private def isExampleParams? (views : Array DefView) : Option (List Name) :=
  if views.size == 1 &&
     views[0]!.kind == .example &&
     views[0]!.binders.getArgs.size > 0 &&
     views[0]!.binders.getArgs.all (·.isIdent) then
    some (views[0]!.binders.getArgs.toList.map (·.getId))
  else
    none

private def getPendingMVarErrorMessage (views : Array DefView) : MessageData :=
  if let .some ids := isMultiConstant? views then
    MessageData.note m!"Multiple constants cannot be declared in a single declaration. \
      {interpretedAsParameters (ids)}"
  else if views.all (·.kind.isTheorem) then
    MessageData.note "All parameter types and holes (e.g., `_`) in the header of a theorem are resolved \
      before the proof is processed; information from the proof cannot be used to infer what these values should be"
  else if let .some ids := isExampleParams? views then
    MessageData.note m!"Examples do not have names. {interpretedAsParameters ids}"
    else
      MessageData.note "Because this declaration's type has been explicitly provided, all parameter \
        types and holes (e.g., `_`) in its header are resolved before its body is processed; \
        information from the declaration body cannot be used to infer what these values should be"
where
  interpretedAsParameters (ids : List Name) : MessageData :=
    let idsStr := ids.map (m!"`{.ofName ·}`") |>.toOxford
    let paramsStr := ids.map (m!"`({.ofName ·} : _)`") |>.toOxford
    m!"The identifier{ids.length.plural} {idsStr} {ids.length.plural "is" "are"} being interpreted \
      as {ids.length.plural "a parameter" "parameters"} {paramsStr}."

/--
Convert terms of the form `OfNat <type> (OfNat.ofNat Nat <num> ..)` into `OfNat <type> <num>`.
We use this method on instance declaration types.
The motivation is to address a recurrent mistake when users forget to use `nat_lit` when declaring `OfNat` instances.
See issues #1389 and #875
-/
private def cleanupOfNat (type : Expr) : MetaM Expr := do
  Meta.transform type fun e => do
    if !e.isAppOfArity ``OfNat 2 then return .continue
    let arg ← instantiateMVarsProfiling e.appArg!
    if !arg.isAppOfArity ``OfNat.ofNat 3 then return .continue
    let argArgs := arg.getAppArgs
    if !argArgs[0]!.isConstOf ``Nat then return .continue
    let eNew := mkApp e.appFn! argArgs[1]!
    return .done eNew

/--
Elaborates only the declaration view headers. We have to elaborate the headers first because we
support mutually recursive declarations in Lean 4.
-/
private def elabHeaders (views : Array DefView) (expandedDeclIds : Array ExpandDeclIdResult)
    (bodyPromises : Array (IO.Promise (Option BodyProcessedSnapshot)))
    (tacPromises : Array (IO.Promise Tactic.TacticParsedSnapshot)) :
    TermElabM (Array DefViewElabHeader) := do
  withAutoBoundImplicitForbiddenPred (fun n => expandedDeclIds.any (·.shortName == n)) do
    let mut headers := #[]
    -- Can we reuse the result for a body? For starters, all headers (even those below the body)
    -- must be reusable
    let mut reuseBody := views.all (·.headerSnap?.any (·.old?.isSome))
    for view in views, ⟨shortDeclName, declName, levelNames, docString?⟩ in expandedDeclIds,
        tacPromise in tacPromises, bodyPromise in bodyPromises do
      let mut reusableResult? := none
      let mut oldBodySnap? := none
      let mut oldTacSnap? := none
      if let some snap := view.headerSnap? then
        -- by the `DefView.headerSnap?` invariant, safe to reuse results at this point, so let's
        -- wait for them!
        if let some old := snap.old?.bind (·.val.get) then
          -- Transition from `DefView.snap?` to `DefViewElabHeader.tacSnap?` invariant: if all
          -- headers and all previous bodies could be reused, then the state at the *start* of the
          -- top-level tactic block (if any) is unchanged
          let reuseTac := reuseBody
          -- Transition from `DefView.snap?` to `DefViewElabHeader.bodySnap?` invariant: if all
          -- headers and all previous bodies could be reused and this body syntax is unchanged, then
          -- we can reuse the result
          reuseBody := reuseBody &&
            view.value.eqWithInfoAndTraceReuse (← getOptions) old.bodyStx
          -- no syntax guard to store, we already did the necessary checks
          oldBodySnap? := guard reuseBody *> pure ⟨.missing, old.bodySnap⟩
          if oldBodySnap?.isNone then
            -- NOTE: this will eagerly cancel async tasks not associated with an inner snapshot, most
            -- importantly kernel checking and compilation of the top-level declaration
            old.bodySnap.cancelRec
          oldTacSnap? := do
              guard reuseTac
              some ⟨(← old.tacStx?), (← old.tacSnap?)⟩
          let newHeader : DefViewElabHeader := { view, old.view with
            bodySnap? := none, tacSnap? := none }  -- filled below
          reusableResult? := some (newHeader, old.state)
        else
          reuseBody := false

      let mut (newHeader, newState) ←
        withTraceNode `Elab.definition.header (fun _ => pure declName) do
        withRestoreOrSaveFull reusableResult? none do
        withReuseContext view.headerRef do
        withDeprecationContextFromAttrs view.modifiers.attrs do
        applyAttributesAt declName view.modifiers.attrs .beforeElaboration
        withDeclName declName <| withAutoBoundImplicit <| withLevelNames levelNames <|
          elabBindersEx view.binders.getArgs fun xs => do
            let refForElabFunType := view.value
            let mut type ← match view.type? with
              | some typeStx =>
                let type ← elabType typeStx
                registerFailedToInferDefTypeInfo type view
                pure type
              | none =>
                let hole := mkHole refForElabFunType
                let type ← elabType hole
                trace[Elab.definition] ">> type: {type}\n{type.mvarId!}"
                registerFailedToInferDefTypeInfo type view
                pure type
            Term.synthesizeSyntheticMVarsNoPostponing
            if view.isInstance then
              type ← cleanupOfNat type
            let (binderIds, xs) := xs.unzip
            -- TODO: add forbidden predicate using `shortDeclName` from `views`
            let xs ← addAutoBoundImplicits xs (view.declId.getTailPos? (canonicalOnly := true))
            type ← mkForallFVars' xs type
            type ← instantiateMVarsProfiling type
            let levelNames ← getLevelNames
            if view.type?.isSome then
              let pendingMVarIds ← getMVars type
              discard <| logUnassignedUsingErrorInfos pendingMVarIds <|
                getPendingMVarErrorMessage views
            let newHeader : DefViewElabHeaderData := {
              declName, shortDeclName, type, levelNames, binderIds
              numParams := xs.size
            }
            let newHeader : DefViewElabHeader := { view, newHeader with
              bodySnap? := none, tacSnap? := none }
            check headers newHeader
            return newHeader
      if let some snap := view.headerSnap? then
        let (tacStx?, newTacTask?) ← mkTacTask view.value tacPromise
        let cancelTk? := (← readThe Core.Context).cancelTk?
        let bodySnap := {
          stx? := view.value
          reportingRange := .ofOptionInheriting <|
            if newTacTask?.isSome then
              -- Only use first line of body as range when we have incremental tactics as otherwise we
              -- would cover their progress
              view.ref.getPos?.map fun pos => ⟨pos, pos⟩
            else
              getBodyTerm? view.value |>.getD view.value |>.getRange?
          task := bodyPromise.resultD default
          -- We should not cancel the entire body early if we have tactics
          cancelTk? := guard newTacTask?.isNone *> cancelTk?
        }
        snap.new.resolve <| some {
          diagnostics :=
            (← Language.Snapshot.Diagnostics.ofMessageLog (← Core.getAndEmptyMessageLog))
          moreSnaps := (← Core.getAndEmptySnapshotTasks)
          view := newHeader.toDefViewElabHeaderData
          state := newState
          tacStx?
          tacSnap? := newTacTask?
          bodyStx := view.value
          bodySnap
        }
        newHeader := { newHeader with
          -- We should only forward the promise if we are actually waiting on the
          -- corresponding task; otherwise, diagnostics assigned to it will be lost
          tacSnap? := guard newTacTask?.isSome *> some { old? := oldTacSnap?, new := tacPromise }
          bodySnap? := some { old? := oldBodySnap?, new := bodyPromise }
        }
      headers := headers.push newHeader
    return headers
where
  getBodyTerm? (stx : Syntax) : Option Syntax := do
    -- TODO: does not work with partial syntax
    --| `(Parser.Command.declVal| := $body $_suffix:suffix) => body
    guard (stx.isOfKind ``Parser.Command.declValSimple)
    let body := stx[1]
    let whereDeclsOpt := stx[3]
    -- We currently disable incrementality in presence of `where` as we would have to handle the
    -- generated leading `let rec` specially
    guard whereDeclsOpt.isNone
    return body

  /--
  If `body` allows for incremental tactic reporting and reuse, creates a snapshot task out of the
  passed promise with appropriate range, otherwise immediately resolves the promise to a dummy
  value.
  -/
  mkTacTask (body : Syntax) (tacPromise : IO.Promise Tactic.TacticParsedSnapshot) :
      TermElabM (Option Syntax × Option (Language.SnapshotTask Tactic.TacticParsedSnapshot))
   := do
    if let some e := getBodyTerm? body then
      if let `(by $tacs*) := e then
        let cancelTk? := (← readThe Core.Context).cancelTk?
        return (e, some { stx? := mkNullNode tacs, task := tacPromise.resultD default, cancelTk? })
    tacPromise.resolve default
    return (none, none)

/--
  Create auxiliary local declarations `fs` for the given headers using their `shortDeclName` and `type`, given headers, and execute `k fs`.
  The new free variables are tagged as `auxDecl`.
  Remark: `fs.size = headers.size`.
-/
private partial def withFunLocalDecls {α} (headers : Array DefViewElabHeader) (k : Array Expr → TermElabM α) : TermElabM α :=
  let rec loop (i : Nat) (fvars : Array Expr) := do
    if h : i < headers.size then
      let header := headers[i]
      if header.modifiers.isNonrec then
        loop (i+1) fvars
      else
        withAuxDecl header.shortDeclName header.type header.declName fun fvar => loop (i+1) (fvars.push fvar)
    else
      k fvars
  loop 0 #[]

private def expandWhereStructInst : Macro := fun whereStx => do
  let `(Parser.Command.whereStructInst| where%$whereTk $[$structInstFields];* $[$whereDecls?:whereDecls]?) := whereStx
    | Macro.throwUnsupported

  let startOfStructureTkInfo : SourceInfo :=
    match whereTk.getPos? with
    | some pos => .synthetic pos ⟨pos.byteIdx + 1⟩ true
    | none => .none
  -- Position the closing `}` at the end of the trailing whitespace of `where $[$_:letDecl];*`.
  -- We need an accurate range of the generated structure instance in the generated `TermInfo`
  -- so that we can determine the expected type in structure field completion.
  let structureStxTailInfo :=
    whereStx[1].getTailInfo?
    <|> whereStx[0].getTailInfo?
  let endOfStructureTkInfo : SourceInfo :=
    match structureStxTailInfo with
    | some (SourceInfo.original _ _ trailing _) =>
      let tokenPos := trailing.stopPos.prev trailing.str
      let tokenEndPos := trailing.stopPos
      .synthetic tokenPos tokenEndPos true
    | _ => .none

  let body ← `(structInst| { $structInstFields,* })
  let body := body.raw.setInfo <|
    match startOfStructureTkInfo.getPos?, endOfStructureTkInfo.getTailPos? with
    | some startPos, some endPos => .synthetic startPos endPos true
    | _, _ => .none
  match whereDecls? with
  | some whereDecls => expandWhereDecls whereDecls body
  | none => return body

/-
Recall that
```
def declValSimple    := leading_parser " :=\n" >> termParser >> Termination.suffix >> optional Term.whereDecls
def declValEqns      := leading_parser Term.matchAltsWhereDecls
def declVal          := declValSimple <|> declValEqns <|> Term.whereDecls
```

The `Termination.suffix` is ignored here, and extracted in `declValToTerminationHint`.
-/
private def declValToTerm (declVal : Syntax) (expectedType : Expr) : TermElabM Syntax := withRef declVal do
  if declVal.isOfKind ``Parser.Command.declValSimple then
    liftMacroM <| expandWhereDeclsOpt declVal[3] declVal[1]
  else if declVal.isOfKind ``Parser.Command.declValEqns then
    expandMatchAltsWhereDecls declVal[0] expectedType
  else if declVal.isOfKind ``Parser.Command.whereStructInst then
    liftMacroM <| expandWhereStructInst declVal
  else if declVal.isMissing then
    throwErrorAt declVal "declaration body is missing"
  else
    throwErrorAt declVal "unexpected declaration body"

/-- Elaborates the termination hints in a `declVal` syntax. -/
private def declValToTerminationHint (declVal : Syntax) : TermElabM TerminationHints :=
  if declVal.isOfKind ``Parser.Command.declValSimple then
    elabTerminationHints ⟨declVal[2]⟩
  else if declVal.isOfKind ``Parser.Command.declValEqns then
    elabTerminationHints ⟨declVal[0][1]⟩
  else
    return .none

/-- Builds the view of a `where ... finally` section in a `declVal` syntax. -/
private def declValToWhereFinally (declVal : Syntax) : TermElabM WhereFinallyView := withRef declVal do
  if declVal.isOfKind ``Parser.Command.declValSimple then
    mkWhereFinallyView ⟨declVal[3][0]⟩
  else if declVal.isOfKind ``Parser.Command.declValEqns then
    mkWhereFinallyView ⟨declVal[0][2][0]⟩
  else if declVal.isOfKind ``Parser.Command.whereStructInst then
    mkWhereFinallyView ⟨declVal[2][0]⟩
  else
    return .none

/--
Runs `k` with a restricted local context where only section variables from `vars` are included that
* are directly referenced in any `headers`,
* are included in `sc.includedVars` (via the `include` command),
* are directly referenced in any variable included by these rules, OR
* are instance-implicit variables that only reference section variables included by these rules AND
  are not listed in `sc.omittedVars` (via `omit`; note that `omit` also subtracts from
  `sc.includedVars`).

If `check` is false, no exceptions will be produced.
-/
private def withHeaderSecVars {α} (vars : Array Expr) (sc : Command.Scope) (headers : Array DefViewElabHeader)
    (k : Array Expr → TermElabM α) (check := true) : TermElabM α := do
  let mut revSectionFVars : Std.HashMap FVarId Name := {}
  for (uid, var) in (← read).sectionFVars do
    revSectionFVars := revSectionFVars.insert var.fvarId! uid
  let (_, used) ← collectUsed revSectionFVars |>.run {}
  let (lctx, localInsts, vars) ← removeUnused vars used
  withLCtx lctx localInsts <| k vars
where
  collectUsed revSectionFVars : StateRefT CollectFVars.State MetaM Unit := do
    -- directly referenced in headers
    headers.forM (·.type.collectFVars)
    -- included by `include`
    for var in vars do
      if let some uid := revSectionFVars[var.fvarId!]? then
        if sc.includedVars.contains uid then
          modify (·.add var.fvarId!)
    -- transitively referenced
    get >>= (·.addDependencies) >>= set
    if check then
      for var in (← get).fvarIds do
        if let some uid := revSectionFVars[var]? then
          if sc.omittedVars.contains uid then
            throwError "cannot omit referenced section variable `{Expr.fvar var}`"
    -- instances (`addDependencies` unnecessary as by definition they may only reference variables
    -- already included)
    for var in vars do
      let ldecl ← getFVarLocalDecl var
      if let some uid := revSectionFVars[var.fvarId!]? then
        if sc.omittedVars.contains uid then
          continue
      let st ← get
      if ldecl.binderInfo.isInstImplicit && (← getFVars ldecl.type).all st.fvarSet.contains then
        modify (·.add ldecl.fvarId)
  getFVars (e : Expr) : MetaM (Array FVarId) :=
    (·.2.fvarIds) <$> e.collectFVars.run {}

register_builtin_option deprecated.oldSectionVars : Bool := {
  defValue := false
  descr    := "re-enable deprecated behavior of including exactly the section variables used in a declaration"
}

register_builtin_option linter.unusedSectionVars : Bool := {
  defValue := true
  descr := "enable the 'unused section variables in theorem body' linter"
}

register_builtin_option debug.proofAsSorry : Bool := {
  defValue := false
  descr    := "replace the bodies (proofs) of theorems with `sorry`"
}

/-- Returns true if `k` is a theorem, option `debug.proofAsSorry` is set to true, and the environment contains the axiom `sorryAx`. -/
private def useProofAsSorry (k : DefKind) : CoreM Bool := do
  if k.isTheorem then
    if debug.proofAsSorry.get (← getOptions) then
      if (← getEnv).contains ``sorryAx then
        return true
  return false

private def elabFunValues (headers : Array DefViewElabHeader) (vars : Array Expr) (sc : Command.Scope) : TermElabM (Array Expr) :=
  headers.mapM fun header => do
    let mut reusableResult? := none
    if let some snap := header.bodySnap? then
      if let some old := snap.old? then
        -- guaranteed reusable as by the `bodySnap?` invariant, so let's wait on the previous
        -- elaboration
        if let some old := old.val.get then
          snap.new.resolve <| some old
          reusableResult? := some (old.value, old.state)
        else
          -- make sure to cancel any async tasks that may still be running (e.g. kernel and codegen)
          old.val.cancelRec

    let (val, state) ← withRestoreOrSaveFull reusableResult? header.tacSnap? do
      withReuseContext header.value do
      withTraceNode `Elab.definition.value (fun _ => pure header.declName) do
      withDeprecationContextFromAttrs header.modifiers.attrs <| withDeclName header.declName <| withLevelNames header.levelNames do
      let valStx ← declValToTerm header.value header.type
      (if header.kind.isTheorem && !deprecated.oldSectionVars.get (← getOptions) then withHeaderSecVars vars sc #[header] else fun x => x #[]) fun vars => do
      withLCtx' ((← getLCtx).modifyLocalDecls fun decl => decl.setType decl.type.cleanupAnnotations) do
      forallBoundedTelescope header.type header.numParams (cleanupAnnotations := true) fun xs type => do
        -- Add new info nodes for new fvars. The server will detect all fvars of a binder by the binder's source location.
        for h : i in *...header.binderIds.size do
          -- skip auto-bound prefix in `xs`
          addLocalVarInfo header.binderIds[i] xs[header.numParams - header.binderIds.size + i]!
        let val ← if (← useProofAsSorry header.kind) then
          mkSorry type false
        else withReader ({ · with tacSnap? := header.tacSnap? }) do
          -- Store instantiated body in info tree for the benefit of the unused variables linter
          -- and other metaprograms that may want to inspect it without paying for the instantiation
          -- again
          withInfoContext' valStx
            (mkInfo := (pure <| .inl <| mkBodyInfo valStx ·))
            (mkInfoOnError := (pure <| mkBodyInfo valStx none))
            do
              -- synthesize mvars here to force the top-level tactic block (if any) to run
              let val ← elabTermEnsuringType valStx type <* synthesizeSyntheticMVarsNoPostponing
              -- NOTE: without this `instantiatedMVars`, `mkLambdaFVars` may leave around a redex that
              -- leads to more section variables being included than necessary
              instantiateMVarsProfiling val
        let val ← mkLambdaFVars xs val
        if header.type?.isNone && (← getEnv).header.isModule && !(← getEnv).isExporting &&
            !isPrivateName header.declName && header.kind != .example then
          -- If the type of a non-exposed definition was elided, we need to check after the fact
          -- whether it is in fact well-formed.
          withRef header.declId do
          withExporting do
            let type ← instantiateMVars type
            Meta.check type
        if Linter.getLinterValue linter.unusedSectionVars (← Linter.getLinterOptions) && !header.type.hasSorry && !val.hasSorry then
          let unusedVars ← vars.filterMapM fun var => do
            let varDecl ← var.fvarId!.getDecl
            return if sc.includedVars.contains varDecl.userName ||
                header.type.containsFVar var.fvarId! || val.containsFVar var.fvarId! ||
                (← vars.anyM (fun v => return (← v.fvarId!.getType).containsFVar var.fvarId!)) then
              none
            else
              if varDecl.userName.hasMacroScopes && varDecl.binderInfo.isInstImplicit then
                some m!"[{varDecl.type}]"
              else
                some m!"{var}"
          if unusedVars.size > 0 then
            Linter.logLint linter.unusedSectionVars header.ref
              m!"automatically included section variable(s) unused in theorem `{header.declName}`:\
              \n  {MessageData.joinSep unusedVars.toList "\n  "}\
              \nconsider restructuring your `variable` declarations so that the variables are not \
                in scope or explicitly omit them:\
              \n  omit {MessageData.joinSep unusedVars.toList " "} in theorem ..."
        return val
    if let some snap := header.bodySnap? then
      snap.new.resolve <| some {
        diagnostics :=
          (← Language.Snapshot.Diagnostics.ofMessageLog (← Core.getAndEmptyMessageLog))
        moreSnaps := (← Core.getAndEmptySnapshotTasks)
        state
        value := val
      }
    return val

private def collectUsed (headers : Array DefViewElabHeader) (values : Array Expr) (toLift : List LetRecToLift)
    : StateRefT CollectFVars.State MetaM Unit := do
  headers.forM fun header => header.type.collectFVars
  values.forM fun val => val.collectFVars
  toLift.forM fun letRecToLift => do
    letRecToLift.type.collectFVars
    letRecToLift.val.collectFVars

private def removeUnusedVars (vars : Array Expr) (headers : Array DefViewElabHeader) (values : Array Expr) (toLift : List LetRecToLift)
    : TermElabM (LocalContext × LocalInstances × Array Expr) := do
  let (_, used) ← (collectUsed headers values toLift).run {}
  removeUnused vars used

private def withUsed {α} (vars : Array Expr) (headers : Array DefViewElabHeader) (values : Array Expr) (toLift : List LetRecToLift)
    (k : Array Expr → TermElabM α) : TermElabM α := do
  let (lctx, localInsts, vars) ← removeUnusedVars vars headers values toLift
  withLCtx lctx localInsts <| k vars

private def isExample (views : Array DefView) : Bool :=
  views.any (·.kind.isExample)

private def isTheorem (views : Array DefView) : Bool :=
  views.any (·.kind.isTheorem)

private def instantiateMVarsAtHeader (header : DefViewElabHeader) : TermElabM DefViewElabHeader := do
  let type ← instantiateMVarsProfiling header.type
  pure { header with type := type }

private def instantiateMVarsAtLetRecToLift (toLift : LetRecToLift) : TermElabM LetRecToLift := do
  let type ← instantiateMVarsProfiling toLift.type
  let val ← instantiateMVarsProfiling toLift.val
  pure { toLift with type, val }

private def typeHasRecFun (type : Expr) (funFVars : Array Expr) (letRecsToLift : List LetRecToLift) : Option FVarId :=
  let occ? := type.find? fun e => match e with
    | Expr.fvar fvarId => funFVars.contains e || letRecsToLift.any fun toLift => toLift.fvarId == fvarId
    | _ => false
  match occ? with
  | some (Expr.fvar fvarId) => some fvarId
  | _ => none

private def getFunName (fvarId : FVarId) (letRecsToLift : List LetRecToLift) : TermElabM Name := do
  match (← fvarId.findDecl?) with
  | some decl => return decl.userName
  | none =>
    /- Recall that the FVarId of nested let-recs are not in the current local context. -/
    match letRecsToLift.findSome? fun toLift => if toLift.fvarId == fvarId then some toLift.shortDeclName else none with
    | none   => throwError "unknown function"
    | some n => return n

/--
Ensures that the of let-rec definition types do not contain functions being defined.
In principle, this test can be improved. We could perform it after we separate the set of functions is strongly connected components.
However, this extra complication doesn't seem worth it.
-/
private def checkLetRecsToLiftTypes (funVars : Array Expr) (letRecsToLift : List LetRecToLift) : TermElabM Unit :=
  letRecsToLift.forM fun toLift =>
    match typeHasRecFun toLift.type funVars letRecsToLift with
    | none        => pure ()
    | some fvarId => do
      let fnName ← getFunName fvarId letRecsToLift
      throwErrorAt toLift.ref "invalid type in `let rec`, it uses `{fnName}` which is being defined simultaneously"

private structure ExprWithHoles where
  ref : Syntax
  expr : Expr

private def ExprWithHoles.getHoles (e : ExprWithHoles) : TermElabM (Array MVarId) := withRef e.ref do
  -- We do not want to see delayed assignments
  let goals ← getMVarsNoDelayed e.expr
  -- We only want synthetic opaque metavariables
  let goals ← goals.filterM (MetavarKind.isSyntheticOpaque <$> ·.getKind)
  -- Do not include metavariables generated by letrec lifting; these will be solved while lifting
  let goals ← goals.filterM (not <$> isLetRecAuxMVar ·)
  -- We want goals to appear in a deterministic order, so we sort by mvar index
  let goals ← goals.mapM fun goal => return ((← goal.getDecl).index, goal)
  return goals.insertionSort (·.fst < ·.fst) |>.map (·.snd)

private def fillHolesFromWhereFinally (name : Name) (es : Array ExprWithHoles) (whereFinally : WhereFinallyView)
    (attrs : Array Attribute) : TermElabM PUnit := do
  if whereFinally.isNone then return
  let goals := (← es.mapM fun e => e.getHoles).flatten

  -- Exit exporting context if entering proof(s), analogous to `Term.runTactic`.
  -- NOTE: when entering a proof/data mix, we must conservatively default to not changing the
  -- context.
  let wasExporting := (← getEnv).isExporting
  let isNoLongerExporting ← pure wasExporting <&&> goals.allM fun mvarId => do
    mvarId.withContext do
      isProp (← mvarId.getType)

  let mut goals' := goals
  if isNoLongerExporting then
    goals' ← goals.mapM fun mvarId => do
      let mvarDecl ← getMVarDecl mvarId
      return (← mkFreshExprMVarAt mvarDecl.lctx mvarDecl.localInstances mvarDecl.type mvarDecl.kind mvarDecl.userName).mvarId!

  withExporting (isExporting := wasExporting && !isNoLongerExporting) do
  Lean.Elab.Term.TermElabM.run' do
  withDeprecationContextFromAttrs attrs do
  Term.withDeclName name do
  withRef whereFinally.ref do
    unless goals.isEmpty do
      -- make info from `runTactic` available
      goals'.forM fun goal => pushInfoTree (.hole goal)
      -- assign goals
      let remainingGoals ← Tactic.run goals'[0]! do
        Tactic.setGoals goals'.toList
        Tactic.withTacticInfoContext whereFinally.ref do
          Tactic.evalTactic whereFinally.tactic
      -- complain if any goals remain
      unless remainingGoals.isEmpty do
        Term.reportUnsolvedGoals remainingGoals
      if isNoLongerExporting then
        for mvarId in goals, mvarId' in goals' do
          let mut e ← instantiateExprMVars (.mvar mvarId')
          if !e.isFVar then
            e ← mvarId'.withContext do
              withExporting (isExporting := wasExporting) do
                abstractProof e
          mvarId.assign e

namespace MutualClosure

/-- A mapping from FVarId to Set of FVarIds. -/
abbrev UsedFVarsMap := FVarIdMap FVarIdSet

/--
Create the `UsedFVarsMap` mapping that takes the variable id for the mutually recursive functions being defined to the set of
free variables in its definition.

For `mainFVars`, this is just the set of section variables `sectionVars` used.
For nested let-rec functions, we collect their free variables.

Recall that a `let rec` expressions are encoded as follows in the elaborator.
```lean
let rec
  f : A := t,
  g : B := s;
body
```
is encoded as
```lean
let f : A := ?m₁;
let g : B := ?m₂;
body
```
where `?m₁` and `?m₂` are synthetic opaque metavariables. That are assigned by this module.
We may have nested `let rec`s.
```lean
let rec f : A :=
    let rec g : B := t;
    s;
body
```
is encoded as
```lean
let f : A := ?m₁;
body
```
and the body of `f` is stored the field `val` of a `LetRecToLift`. For the example above,
we would have a `LetRecToLift` containing:
```
{
  mvarId := m₁,
  val    := `(let g : B := ?m₂; body)
  ...
}
```
Note that `g` is not a free variable at `(let g : B := ?m₂; body)`. We recover the fact that
`f` depends on `g` because it contains `m₂`
-/
private def mkInitialUsedFVarsMap [Monad m] [MonadMCtx m] (sectionVars : Array Expr) (mainFVarIds : Array FVarId) (letRecsToLift : Array LetRecToLift)
    : m UsedFVarsMap := do
  let mut sectionVarSet := {}
  for var in sectionVars do
    sectionVarSet := sectionVarSet.insert var.fvarId!
  let mut usedFVarMap := {}
  for mainFVarId in mainFVarIds do
    usedFVarMap := usedFVarMap.insert mainFVarId sectionVarSet
  for toLift in letRecsToLift do
    let mut state := Lean.collectFVars {} toLift.val
    state := Lean.collectFVars state toLift.type
    let mut set := {}
    /- toLift.val may contain metavariables that are placeholders for nested let-recs. We should collect the fvarId
       for the associated let-rec because we need this information to compute the fixpoint later. -/
    let mvarIds := (toLift.val.collectMVars {}).result
    for mvarId in mvarIds do
      let root ← getDelayedMVarRoot mvarId
      match letRecsToLift.findSome? fun (toLift : LetRecToLift) => if toLift.mvarId == root then some toLift.fvarId else none with
      | some fvarId => set := set.insert fvarId
      | none        =>
        /- If the metavariable is not a nested let-rec, it may contribute additional free-variable
           dependencies not caught in the fixed-point routine. In particular, delayed assignments
           due to `match` expressions or tactic blocks induce fvar dependencies that we need to
           account for (see #6927) but cannot ascertain through instantiation if those expressions
           contain still-unassigned metavariable placeholders for other let-recs. See Note
           [Delayed-Assigned Metavariables in Free Variable Collection] for more information. -/
        let some rootAssignment ← getExprMVarAssignment? root | continue
        state := Lean.collectFVars state rootAssignment
    set := state.fvarSet.union set
    usedFVarMap := usedFVarMap.insert toLift.fvarId set
  return usedFVarMap

/-!
The let-recs may invoke each other. Example:
```
let rec
  f (x : Nat) := g x + y
  g : Nat → Nat
    | 0   => 1
    | x+1 => f x + z
```
`y` is free variable in `f`, and `z` is a free variable in `g`.
To close `f` and `g`, `y` and `z` must be in the closure of both.
That is, we need to generate the top-level definitions.
```
def f (y z x : Nat) := g y z x + y
def g (y z : Nat) : Nat → Nat
  | 0 => 1
  | x+1 => f y z x + z
```
-/
namespace FixPoint

structure State where
  usedFVarsMap : UsedFVarsMap := {}
  modified     : Bool         := false

abbrev M := ReaderT (Array FVarId) $ StateM State

private def isModified : M Bool := do pure (← get).modified
private def resetModified : M Unit := modify fun s => { s with modified := false }
private def markModified : M Unit := modify fun s => { s with modified := true }
private def getUsedFVarsMap : M UsedFVarsMap := do pure (← get).usedFVarsMap
private def modifyUsedFVars (f : UsedFVarsMap → UsedFVarsMap) : M Unit := modify fun s => { s with usedFVarsMap := f s.usedFVarsMap }

-- merge s₂ into s₁
private def merge (s₁ s₂ : FVarIdSet) : M FVarIdSet :=
  s₂.foldlM (init := s₁) fun s₁ k => do
    if s₁.contains k then
      return s₁
    else
      markModified
      return s₁.insert k

private def updateUsedVarsOf (fvarId : FVarId) : M Unit := do
  let usedFVarsMap ← getUsedFVarsMap
  match usedFVarsMap.get? fvarId with
  | none         => return ()
  | some fvarIds =>
    let fvarIdsNew ← fvarIds.foldlM (init := fvarIds) fun fvarIdsNew fvarId' => do
      if fvarId == fvarId' then
        return fvarIdsNew
      else
        match usedFVarsMap.get? fvarId' with
        | none => return fvarIdsNew
          /- We are being sloppy here `otherFVarIds` may contain free variables that are
             not in the context of the let-rec associated with fvarId.
             We filter these out-of-context free variables later. -/
        | some otherFVarIds => merge fvarIdsNew otherFVarIds
    modifyUsedFVars fun usedFVars => usedFVars.insert fvarId fvarIdsNew

private partial def fixpoint : Unit → M Unit
  | _ => do
    resetModified
    let letRecFVarIds ← read
    letRecFVarIds.forM updateUsedVarsOf
    if (← isModified) then
      fixpoint ()

def run (letRecFVarIds : Array FVarId) (usedFVarsMap : UsedFVarsMap) : UsedFVarsMap :=
  let (_, s) := fixpoint () |>.run letRecFVarIds |>.run { usedFVarsMap := usedFVarsMap }
  s.usedFVarsMap

end FixPoint

abbrev FreeVarMap := FVarIdMap (Array FVarId)

private def mkFreeVarMap [Monad m] [MonadMCtx m]
    (sectionVars : Array Expr) (mainFVarIds : Array FVarId)
    (recFVarIds : Array FVarId) (letRecsToLift : Array LetRecToLift) : m FreeVarMap := do
  let usedFVarsMap   ← mkInitialUsedFVarsMap sectionVars mainFVarIds letRecsToLift
  let letRecFVarIds  := letRecsToLift.map fun toLift => toLift.fvarId
  let usedFVarsMap   := FixPoint.run letRecFVarIds usedFVarsMap
  let mut freeVarMap := {}
  for toLift in letRecsToLift do
    let lctx       := toLift.lctx
    let fvarIdsSet := usedFVarsMap.get? toLift.fvarId |>.get!
    let fvarIds    := fvarIdsSet.foldl (init := #[]) fun fvarIds fvarId =>
      if lctx.contains fvarId && !recFVarIds.contains fvarId then
        fvarIds.push fvarId
      else
        fvarIds
    freeVarMap := freeVarMap.insert toLift.fvarId fvarIds
  return freeVarMap

structure ClosureState where
  newLocalDecls : Array LocalDecl := #[]
  localDecls    : Array LocalDecl := #[]
  newLetDecls   : Array LocalDecl := #[]
  exprArgs      : Array Expr      := #[]

private def pickMaxFVar? (lctx : LocalContext) (fvarIds : Array FVarId) : Option FVarId :=
  fvarIds.getMax? fun fvarId₁ fvarId₂ => (lctx.get! fvarId₁).index < (lctx.get! fvarId₂).index

private def preprocess (e : Expr) : TermElabM Expr := do
  let e ← instantiateMVarsProfiling e
  -- which let-decls are dependent. We say a let-decl is dependent if its lambda abstraction is type incorrect.
  Meta.check e
  pure e

/-- Push free variables in `s` to `toProcess` if they are not already there. -/
private def pushNewVars (toProcess : Array FVarId) (s : CollectFVars.State) : Array FVarId :=
  s.fvarSet.foldl (init := toProcess) fun toProcess fvarId =>
    if toProcess.contains fvarId then toProcess else toProcess.push fvarId

private def pushLocalDecl (toProcess : Array FVarId) (fvarId : FVarId) (userName : Name) (type : Expr) (bi : BinderInfo) (kind : LocalDeclKind)
    : StateRefT ClosureState TermElabM (Array FVarId) := do
  let type ← preprocess type
  modify fun s => { s with
    newLocalDecls := s.newLocalDecls.push <| LocalDecl.cdecl default fvarId userName type bi kind
    exprArgs      := s.exprArgs.push (mkFVar fvarId)
  }
  return pushNewVars toProcess (collectFVars {} type)

private partial def mkClosureForAux (toProcess : Array FVarId) : StateRefT ClosureState TermElabM Unit := do
  let lctx ← getLCtx
  match pickMaxFVar? lctx toProcess with
  | none        => return ()
  | some fvarId =>
    trace[Elab.definition.mkClosure] "toProcess: {toProcess.map mkFVar}, maxVar: {mkFVar fvarId}"
    let toProcess := toProcess.erase fvarId
    let localDecl ← fvarId.getDecl
    match localDecl with
    | .cdecl _ _ userName type bi k =>
      let toProcess ← pushLocalDecl toProcess fvarId userName type bi k
      mkClosureForAux toProcess
    | .ldecl _ _ userName type val nondep k =>
      let zetaDeltaFVarIds ← getZetaDeltaFVarIds
      -- Note: If `nondep` is true then `zetaDeltaFVarIds.contains fvarId` must be false.
      if nondep || !zetaDeltaFVarIds.contains fvarId then
        /- Nondependent let-decl. See comment at src/Lean/Meta/Closure.lean -/
        let toProcess ← pushLocalDecl toProcess fvarId userName type .default k
        mkClosureForAux toProcess
      else
        /- Dependent let-decl. -/
        let type ← preprocess type
        let val  ← preprocess val
        modify fun s => { s with
          newLetDecls   := s.newLetDecls.push <| .ldecl default fvarId userName type val false k,
          /- We don't want to interleave let and lambda declarations in our closure. So, we expand any occurrences of fvarId
             at `newLocalDecls` and `localDecls` -/
          newLocalDecls := s.newLocalDecls.map (·.replaceFVarId fvarId val)
          localDecls := s.localDecls.map (·.replaceFVarId fvarId val)
        }
        mkClosureForAux (pushNewVars toProcess (collectFVars (collectFVars {} type) val))

private partial def mkClosureFor (freeVars : Array FVarId) (localDecls : Array LocalDecl) : TermElabM ClosureState := do
  let (_, s) ← mkClosureForAux freeVars |>.run { localDecls := localDecls }
  return { s with
    newLocalDecls := s.newLocalDecls.reverse
    newLetDecls   := s.newLetDecls.reverse
    exprArgs      := s.exprArgs.reverse
  }

structure LetRecClosure where
  ref        : Syntax
  localDecls : Array LocalDecl
  /-- Expression used to replace occurrences of the let-rec `FVarId`. -/
  closed     : Expr
  toLift     : LetRecToLift

private def mkLetRecClosureFor (toLift : LetRecToLift) (freeVars : Array FVarId) : TermElabM LetRecClosure := do
  let lctx := toLift.lctx
  withLCtx lctx toLift.localInstances do
  /-
    Recall that `toLift.type` and `toLift.value` may have different binder annotations.
    See issue #1377 for an example.
  -/
  let lambdaArity := toLift.val.getNumHeadLambdas
  forallBoundedTelescope toLift.type lambdaArity fun xs type => do
    let val := toLift.val.beta xs
    let lctx ← getLCtx
    let s ← mkClosureFor freeVars <| xs.map fun x => lctx.get! x.fvarId!
    let cleanLocalDecls := s.localDecls.map fun decl => decl.setType <| decl.type.cleanupAnnotations
    let type := Closure.mkForall s.localDecls <| Closure.mkForall s.newLetDecls type
    let val  := Closure.mkLambda cleanLocalDecls <| Closure.mkLambda s.newLetDecls val
    let c    := mkAppN (Lean.mkConst toLift.declName) s.exprArgs
    toLift.mvarId.assign c
    return {
      ref        := toLift.ref
      localDecls := s.newLocalDecls
      closed     := c
      toLift     := { toLift with val, type }
    }

private def mkLetRecClosures (sectionVars : Array Expr) (mainFVarIds : Array FVarId) (recFVarIds : Array FVarId) (letRecsToLift : Array LetRecToLift) : TermElabM (List LetRecClosure) := do
  -- Compute the set of free variables (excluding `recFVarIds`) for each let-rec.
  let mut letRecsToLift := letRecsToLift
  let mut freeVarMap    ← mkFreeVarMap sectionVars mainFVarIds recFVarIds letRecsToLift
  let mut result := #[]
  for i in *...letRecsToLift.size do
    if letRecsToLift[i]!.val.hasExprMVar then
      -- This can happen when this particular let-rec has nested let-rec that have been resolved in previous iterations.
      -- This code relies on the fact that nested let-recs occur before the outer most let-recs at `letRecsToLift`.
      -- Unresolved nested let-recs appear as metavariables before they are resolved. See `assignExprMVar` at `mkLetRecClosureFor`
      let valNew ← instantiateMVarsProfiling letRecsToLift[i]!.val
      letRecsToLift := letRecsToLift.modify i fun t => { t with val := valNew }
      -- We have to recompute the `freeVarMap` in this case. This overhead should not be an issue in practice.
      freeVarMap ← mkFreeVarMap sectionVars mainFVarIds recFVarIds letRecsToLift
    let toLift := letRecsToLift[i]!
    result := result.push (← mkLetRecClosureFor toLift (freeVarMap.get? toLift.fvarId).get!)
  return result.toList

/-- Mapping from FVarId of mutually recursive functions being defined to "closure" expression. -/
abbrev Replacement := FVarIdMap Expr

def insertReplacementForMainFns (r : Replacement) (sectionVars : Array Expr) (mainHeaders : Array DefViewElabHeader) (mainFVars : Array Expr) : Replacement :=
  mainFVars.size.fold (init := r) fun i _ r =>
    r.insert mainFVars[i].fvarId! (mkAppN (Lean.mkConst mainHeaders[i]!.declName) sectionVars)


def insertReplacementForLetRecs (r : Replacement) (letRecClosures : List LetRecClosure) : Replacement :=
  letRecClosures.foldl (init := r) fun r c =>
    r.insert c.toLift.fvarId c.closed

def isApplicable (r : Replacement) (e : Expr) : Bool :=
  Option.isSome <| e.findExt? fun e =>
    if e.hasFVar then
      match e with
      | .fvar fvarId => if r.contains fvarId then .found else .done
      | _ => .visit
    else
      .done

def Replacement.apply (r : Replacement) (e : Expr) : Expr :=
  -- Remark: if `r` is not a singleton, then declaration is using `mutual` or `let rec`,
  -- and there is a big chance `isApplicable r e` is true.
  if r.size == 1 && !isApplicable r e then
    e
  else
    e.replace fun e => match e with
      | .fvar fvarId => match r.get? fvarId with
        | some c => some c
        | _      => none
      | _ => none

def pushMain (preDefs : Array PreDefinition) (sectionVars : Array Expr) (mainHeaders : Array DefViewElabHeader) (mainVals : Array Expr)
    : TermElabM (Array PreDefinition) :=
  mainHeaders.size.foldM (init := preDefs) fun i _ preDefs => do
    let header := mainHeaders[i]
    let termination ← declValToTerminationHint header.value
    let termination := termination.rememberExtraParams header.numParams mainVals[i]!
    let value ← mkLambdaFVars sectionVars mainVals[i]!
    let type ← mkForallFVars sectionVars header.type
    if header.kind.isTheorem then
      unless (← isProp type) do
        throwErrorAt header.ref "type of theorem `{header.declName}` is not a proposition{indentExpr type}"
    return preDefs.push {
      ref         := getDeclarationSelectionRef header.ref
      kind        := header.kind
      declName    := header.declName
      binders     := header.binders
      numSectionVars := sectionVars.size
      levelParams := [], -- we set it later
      modifiers   := header.modifiers
      type, value, termination
    }

def pushLetRecs (preDefs : Array PreDefinition) (letRecClosures : List LetRecClosure) (kind : DefKind) (modifiers : Modifiers) : MetaM (Array PreDefinition) :=
  letRecClosures.foldlM (init := preDefs) fun preDefs c => do
    let type  := Closure.mkForall c.localDecls c.toLift.type
    let value := Closure.mkLambda c.localDecls c.toLift.val
    let kind ← if kind matches .def | .instance | .opaque | .abbrev then
      -- Convert any proof let recs inside a `def` to `theorem` kind
      withLCtx c.toLift.lctx c.toLift.localInstances do
        return if (← inferType c.toLift.type).isProp then .theorem else kind
    else if kind.isTheorem then
      -- Convert any non-proof let recs inside a `theorem` to `def` kind
      withLCtx c.toLift.lctx c.toLift.localInstances do
        return if (← inferType c.toLift.type).isProp then .theorem else .def
    else
      pure kind
    if modifiers.isMeta then
      modifyEnv (markMeta · c.toLift.declName)
    return preDefs.push {
      ref         := c.ref
      declName    := c.toLift.declName
      levelParams := [] -- we set it later
      binders     := c.toLift.binders
      modifiers   := { modifiers with attrs := c.toLift.attrs, docString? := c.toLift.docString? }
      kind, type, value,
      termination := c.toLift.termination
    }

def getKindForLetRecs (mainHeaders : Array DefViewElabHeader) : DefKind :=
  if mainHeaders.any fun h => h.kind.isTheorem then DefKind.«theorem»
  else DefKind.«def»

def getModifiersForLetRecs (mainHeaders : Array DefViewElabHeader) : Modifiers := {
  computeKind :=
    if mainHeaders.any (·.modifiers.isNoncomputable) then .noncomputable
    else if mainHeaders.any (·.modifiers.isMeta) then .meta
    else .regular
  recKind     := if mainHeaders.any fun h => h.modifiers.isPartial then RecKind.partial else RecKind.default
  isUnsafe    := mainHeaders.any fun h => h.modifiers.isUnsafe
}

/--
- `sectionVars`:   The section variables used in the `mutual` block.
- `mainHeaders`:   The elaborated header of the top-level definitions being defined by the mutual block.
- `mainFVars`:     The auxiliary variables used to represent the top-level definitions being defined by the mutual block.
- `mainVals`:      The elaborated value for the top-level definitions
- `letRecsToLift`: The let-rec's definitions that need to be lifted
-/
def main (sectionVars : Array Expr) (mainHeaders : Array DefViewElabHeader) (mainFVars : Array Expr) (mainVals : Array Expr) (letRecsToLift : List LetRecToLift)
    : TermElabM (Array PreDefinition) := do
  -- Store in recFVarIds the fvarId of every function being defined by the mutual block.
  let letRecsToLift := letRecsToLift.toArray
  let mainFVarIds := mainFVars.map Expr.fvarId!
  let recFVarIds  := (letRecsToLift.map fun toLift => toLift.fvarId) ++ mainFVarIds
  withTrackingZetaDelta do
    -- By checking `toLift.type` and `toLift.val` we populate `zetaFVarIds`. See comments at `src/Lean/Meta/Closure.lean`.
    let letRecsToLift ← letRecsToLift.mapM fun toLift => withLCtx toLift.lctx toLift.localInstances do
      Meta.check toLift.type
      Meta.check toLift.val
      return { toLift with val := (← instantiateMVarsProfiling toLift.val), type := (← instantiateMVarsProfiling toLift.type) }
    let letRecClosures ← mkLetRecClosures sectionVars mainFVarIds recFVarIds letRecsToLift
    -- mkLetRecClosures assign metavariables that were placeholders for the lifted declarations.
    let mainVals    ← mainVals.mapM (instantiateMVarsProfiling ·)
    let mainHeaders ← mainHeaders.mapM instantiateMVarsAtHeader
    let letRecClosures ← letRecClosures.mapM fun closure => do pure { closure with toLift := (← instantiateMVarsAtLetRecToLift closure.toLift) }
    -- Replace fvarIds for functions being defined with closed terms
    let r              := insertReplacementForMainFns {} sectionVars mainHeaders mainFVars
    let r              := insertReplacementForLetRecs r letRecClosures
    let mainVals       := mainVals.map r.apply
    let mainHeaders    := mainHeaders.map fun h => { h with type := r.apply h.type }
    let letRecClosures := letRecClosures.map fun c => { c with toLift := { c.toLift with type := r.apply c.toLift.type, val := r.apply c.toLift.val } }
    let letRecKind     := getKindForLetRecs mainHeaders
    let letRecMods     := getModifiersForLetRecs mainHeaders
    pushMain (← pushLetRecs #[] letRecClosures letRecKind letRecMods) sectionVars mainHeaders mainVals

end MutualClosure

private def getAllUserLevelNames (headers : Array DefViewElabHeader) : List Name :=
  if h : 0 < headers.size then
    -- Recall that all top-level functions must have the same levels. See `check` method above
    headers[0].levelNames
  else
    []

/-- Eagerly convert universe metavariables occurring in theorem headers to universe parameters. -/
private def levelMVarToParamHeaders (views : Array DefView) (headers : Array DefViewElabHeader) : TermElabM (Array DefViewElabHeader) := do
  let rec process : StateRefT Nat TermElabM (Array DefViewElabHeader) := do
    let mut newHeaders := #[]
    for view in views, header in headers do
      if ← pure view.kind.isTheorem <||> isProp header.type then
        newHeaders ←
          withLevelNames header.levelNames do
            return newHeaders.push { header with type := (← levelMVarToParam header.type), levelNames := (← getLevelNames) }
      else
        newHeaders := newHeaders.push header
    return newHeaders
  let newHeaders ← (process).run' 1
  newHeaders.mapM fun header => return { header with type := (← instantiateMVarsProfiling header.type) }

/--
Ensures that all declarations given by `preDefs` have distinct names.
Remark: we wait to perform this check until the pre-definition phase because we must account for
auxiliary declarations introduced by `where` and `let rec`.
-/
private def checkAllDeclNamesDistinct (preDefs : Array PreDefinition) : TermElabM Unit := do
  let mut names : Std.HashMap Name Syntax := {}
  for preDef in preDefs do
    let userName := privateToUserName preDef.declName
    if let some dupStx := names[userName]? then
      let errorMsg := m!"`mutual` block contains two declarations of the same name `{userName}`"
      Lean.logErrorAt dupStx errorMsg
      throwErrorAt preDef.ref errorMsg
    names := names.insert userName preDef.ref

structure AsyncBodyInfo where
deriving TypeName

register_builtin_option warn.classDefReducibility : Bool := {
  defValue := true
  descr    := "warn when a `def` of class type is not marked `@[reducible]`, `@[instance_reducible]`, or `@[implicit_reducible]`"
}

register_builtin_option warn.exposeOnPrivate : Bool := {
  defValue := true
  descr    := "warn about uses of `@[expose]` on private declarations"
}

register_builtin_option warn.redundantExpose : Bool := {
  defValue := true
  descr    := "warn about redundant `@[expose]`/`@[no_expose]` attributes"
}

namespace ProofCache

@[extern "lean_proof_reads_begin"]
private opaque proofReadsBegin : BaseIO Unit

@[extern "lean_proof_reads_end"]
private opaque proofReadsEnd : BaseIO (Array (UInt8 × UInt8 × Name))

@[extern "lean_replay_proof_reads"]
private opaque replayProofReads (rows : @& Array (UInt8 × UInt8 × Name)) : BaseIO Unit

@[extern "lean_keyed_cutoff_ext_names"]
private opaque keyedCutoffExtNames (u : Unit) : Array String

@[extern "lean_hash_compacted_value"]
private unsafe opaque compactHash {α : Type} (v : @& α) : IO UInt64

private structure ProofImportDiff where
  anyNameChanged : Bool := false
  sigChanged : Std.HashSet String := {}
  infoChanged : Std.HashSet String := {}
  bodyChanged : Std.HashSet String := {}
  changedSuffixes : Std.HashSet String := {}
  extWholeChanged : Std.HashSet String := {}
  extKeysChanged : Std.HashSet (String × String) := {}
  localModules : Std.HashSet String := {}
  changedMods : Std.HashSet String := {}
  changedOwnerExts : Std.HashSet (String × String) := {}
  syntaxOnly : Std.HashMap String String := {}
  isolatedInitializers : Std.HashSet String := {}
  deriving Inhabited

private structure SavedProofEntry where
  declName : Name
  isRec : Bool := false
  stxHash : UInt64
  localConstNamesHash : UInt64
  localExtHashes : Array (String × UInt64)
  auxNames : Array Name
  realizedNames : Array Name := #[]
  extraModUses : Array ExtraModUse
  reads : Array (UInt8 × UInt8 × Name)
  deriving Inhabited

private structure LoadedProofCache where
  importDiff : ProofImportDiff
  prevConsts : Std.HashMap Name ConstantInfo
  entries : Std.HashMap Name SavedProofEntry
  keyedExts : Array String
  deriving Inhabited

private initialize loadedCacheRef : IO.Ref (Option (Option LoadedProofCache)) ← IO.mkRef none
private initialize newEntriesMutex : Std.Mutex (Array SavedProofEntry) ← Std.Mutex.new #[]
private initialize reusedCountRef : IO.Ref Nat ← IO.mkRef 0
private initialize extHashMemoRef : IO.Ref (Std.HashMap String (USize × UInt64 × Bool)) ← IO.mkRef {}

/-! Compact binary codec for `LPR1` (saved proofs) and `LPD1` (import diff). -/
private def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v &&& 0xff).toUInt8
   |>.push ((v >>> 8) &&& 0xff).toUInt8
   |>.push ((v >>> 16) &&& 0xff).toUInt8
   |>.push ((v >>> 24) &&& 0xff).toUInt8

private def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32 (pushU32 b (v &&& 0xffffffff).toUInt32) (v >>> 32).toUInt32

private def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  (pushU32 b bytes.size.toUInt32).append bytes

private def pushName (b : ByteArray) : Name → ByteArray
  | .anonymous => b.push 0
  | .str p s => pushStr ((pushName b p).push 1) s
  | .num p n => pushU64 ((pushName b p).push 2) n.toUInt64

private structure Reader where
  data : ByteArray
  pos : Nat

private def readU8 (r : Reader) : Option (UInt8 × Reader) :=
  if h : r.pos < r.data.size then some (r.data[r.pos], { r with pos := r.pos + 1 }) else none

private def readU32 (r : Reader) : Option (UInt32 × Reader) :=
  if r.pos + 4 ≤ r.data.size then
    let b0 := r.data[r.pos]!.toUInt32
    let b1 := r.data[r.pos + 1]!.toUInt32
    let b2 := r.data[r.pos + 2]!.toUInt32
    let b3 := r.data[r.pos + 3]!.toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), { r with pos := r.pos + 4 })
  else none

private def readU64 (r : Reader) : Option (UInt64 × Reader) := do
  let (lo, r) ← readU32 r
  let (hi, r) ← readU32 r
  return (lo.toUInt64 ||| (hi.toUInt64 <<< 32), r)

private def readStr (r : Reader) : Option (String × Reader) := do
  let (len, r) ← readU32 r
  let n := len.toNat
  if r.pos + n ≤ r.data.size then
    let s ← String.fromUTF8? (r.data.extract r.pos (r.pos + n))
    return (s, { r with pos := r.pos + n })
  else none

private partial def readNameAux (r : Reader) (acc : Name) : Option (Name × Reader) := do
  let (tag, r) ← readU8 r
  match tag with
  | 0 => return (acc, r)
  | 1 =>
    let (s, r) ← readStr r
    readNameAux r (.str acc s)
  | 2 =>
    let (v, r) ← readU64 r
    readNameAux r (.num acc v.toNat)
  | _ => none

private def pushNameFlat (b : ByteArray) (n : Name) : ByteArray := Id.run do
  let mut parts : Array (Sum String Nat) := #[]
  let mut cur := n
  while !cur.isAnonymous do
    match cur with
    | .str p s => parts := parts.push (.inl s); cur := p
    | .num p k => parts := parts.push (.inr k); cur := p
    | .anonymous => break
  let mut out := b
  for rev in [:parts.size] do
    if let some p := parts[parts.size - 1 - rev]? then
      match p with
      | .inl s => out := pushStr (out.push 1) s
      | .inr k => out := pushU64 (out.push 2) k.toUInt64
  return out.push 0

private def readName (r : Reader) : Option (Name × Reader) :=
  readNameAux r .anonymous

private def readStrSet (r : Reader) : Option (Std.HashSet String × Reader) := do
  let (len, r) ← readU32 r
  let mut r := r
  let mut s := Std.HashSet.emptyWithCapacity len.toNat
  for _ in [:len.toNat] do
    let (v, r') ← readStr r
    r := r'
    s := s.insert v
  return (s, r)

private def readStrPairSet (r : Reader) : Option (Std.HashSet (String × String) × Reader) := do
  let (len, r) ← readU32 r
  let mut r := r
  let mut s := Std.HashSet.emptyWithCapacity len.toNat
  for _ in [:len.toNat] do
    let (a, r1) ← readStr r
    let (b, r2) ← readStr r1
    r := r2
    s := s.insert (a, b)
  return (s, r)

private def readStrMap (r : Reader) : Option (Std.HashMap String String × Reader) := do
  let (len, r) ← readU32 r
  let mut r := r
  let mut m := Std.HashMap.emptyWithCapacity len.toNat
  for _ in [:len.toNat] do
    let (k, r1) ← readStr r
    let (v, r2) ← readStr r1
    r := r2
    m := m.insert k v
  return (m, r)

private def decodeImportDiff (data : ByteArray) : Option ProofImportDiff := do
  let r : Reader := { data, pos := 0 }
  let (mg, r) ← readU32 r
  if mg != 0x3144504C then none -- "LPD1"
  let (anyB, r) ← readU8 r
  let (sigChanged, r) ← readStrSet r
  let (infoChanged, r) ← readStrSet r
  let (bodyChanged, r) ← readStrSet r
  let (changedSuffixes, r) ← readStrSet r
  let (extWholeChanged, r) ← readStrSet r
  let (extKeysChanged, r) ← readStrPairSet r
  let (localModules, r) ← readStrSet r
  let (changedMods, r) ← readStrSet r
  let (changedOwnerExts, r) ← readStrPairSet r
  let (syntaxOnly, r) ← readStrMap r
  let (isolatedInitializers, _) ← readStrSet r
  return {
    anyNameChanged := anyB != 0, sigChanged, infoChanged, bodyChanged, changedSuffixes
    extWholeChanged, extKeysChanged, localModules, changedMods, changedOwnerExts
    syntaxOnly, isolatedInitializers
  }

private def encodeSavedEntries (entries : Array SavedProofEntry) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 4096
  b := pushU32 b 0x3352504C -- "LPR3"
  b := pushU32 b entries.size.toUInt32
  for e in entries do
    b := pushNameFlat b e.declName
    b := b.push (if e.isRec then 1 else 0)
    b := pushU64 b e.stxHash
    b := pushU64 b e.localConstNamesHash
    b := pushU32 b e.localExtHashes.size.toUInt32
    for (ext, h) in e.localExtHashes do
      b := pushStr b ext
      b := pushU64 b h
    b := pushU32 b e.auxNames.size.toUInt32
    for a in e.auxNames do
      b := pushNameFlat b a
    b := pushU32 b e.realizedNames.size.toUInt32
    for rn in e.realizedNames do
      b := pushNameFlat b rn
    b := pushU32 b e.extraModUses.size.toUInt32
    for u in e.extraModUses do
      b := pushNameFlat b u.module
      b := b.push (if u.isExported then 1 else 0)
      b := b.push (if u.isMeta then 1 else 0)
    b := pushU32 b e.reads.size.toUInt32
    for (k, eid, n) in e.reads do
      b := b.push k |>.push eid
      b := pushNameFlat b n
  return b

private def decodeSavedEntries (data : ByteArray) : Option (Std.HashMap Name SavedProofEntry) := do
  let r : Reader := { data, pos := 0 }
  let (mg, r) ← readU32 r
  if mg != 0x3352504C then none -- "LPR3"
  let (nEnt, r) ← readU32 r
  let mut r := r
  let mut out := Std.HashMap.emptyWithCapacity nEnt.toNat
  for _ in [:nEnt.toNat] do
    let (declName, r0) ← readName r
    let (isRecB, r1) ← readU8 r0
    let (stxHash, r2) ← readU64 r1
    let (localConstNamesHash, r3) ← readU64 r2
    let (nExts, r4) ← readU32 r3
    r := r4
    let mut localExtHashes := Array.emptyWithCapacity nExts.toNat
    for _ in [:nExts.toNat] do
      let (ext, ra) ← readStr r
      let (h, rb) ← readU64 ra
      r := rb
      localExtHashes := localExtHashes.push (ext, h)
    let (nAux, r5) ← readU32 r
    r := r5
    let mut auxNames := Array.emptyWithCapacity nAux.toNat
    for _ in [:nAux.toNat] do
      let (a, ra) ← readName r
      r := ra
      auxNames := auxNames.push a
    let (nReal, r5b) ← readU32 r
    r := r5b
    let mut realizedNames := Array.emptyWithCapacity nReal.toNat
    for _ in [:nReal.toNat] do
      let (rn, ra) ← readName r
      r := ra
      realizedNames := realizedNames.push rn
    let (nUses, r6) ← readU32 r
    r := r6
    let mut extraModUses := Array.emptyWithCapacity nUses.toNat
    for _ in [:nUses.toNat] do
      let (m, ra) ← readName r
      let (expB, rb) ← readU8 ra
      let (metaB, rc) ← readU8 rb
      r := rc
      extraModUses := extraModUses.push { module := m, isExported := expB != 0, isMeta := metaB != 0 }
    let (nReads, r7) ← readU32 r
    r := r7
    let mut reads := Array.emptyWithCapacity nReads.toNat
    for _ in [:nReads.toNat] do
      let (k, ra) ← readU8 r
      let (eid, rb) ← readU8 ra
      let (nm, rc) ← readName rb
      r := rc
      reads := reads.push (k, eid, nm)
    out := out.insert declName {
      declName, isRec := isRecB != 0, stxHash, localConstNamesHash, localExtHashes, auxNames, realizedNames, extraModUses, reads
    }
  return out

private unsafe def loadProofCacheOnceUnsafe : IO (Option LoadedProofCache) := do
  if let some cached ← loadedCacheRef.get then
    return cached
  let load : IO (Option LoadedProofCache) := do
    let some prevBase ← IO.getEnv "LEAN_PROOF_CACHE" | return none
    let some diffPath ← IO.getEnv "LEAN_PROOF_DIFF" | return none
    let oleanPath := System.FilePath.mk prevBase
    let serverPath := System.FilePath.mk (prevBase ++ ".server")
    let privPath := System.FilePath.mk (prevBase ++ ".private")
    let preadsPath := System.FilePath.mk (prevBase ++ ".preads")
    unless (← oleanPath.pathExists) && (← preadsPath.pathExists) &&
        (← (System.FilePath.mk diffPath).pathExists) do
      return none
    let diffBytes ← IO.FS.readBinFile diffPath
    let some importDiff := decodeImportDiff diffBytes | return none
    let preadsBytes ← IO.FS.readBinFile preadsPath
    let some entries := decodeSavedEntries preadsBytes | return none
    let mut parts : Array System.FilePath := #[oleanPath]
    if ← serverPath.pathExists then parts := parts.push serverPath
    if ← privPath.pathExists then parts := parts.push privPath
    let loaded ← readModuleDataParts parts
    if loaded.isEmpty then return none
    -- Keep compacted regions alive for process lifetime so reused Exprs remain valid until writeModule.
    let mut totalConsts := 0
    for (md, region) in loaded do
      Runtime.forget region
      totalConsts := totalConsts + md.constants.size
    let mut prevConsts := Std.HashMap.emptyWithCapacity totalConsts
    for (md, _) in loaded do
      for c in md.constants do
        prevConsts := prevConsts.insert c.name c
    return some {
      importDiff, prevConsts, entries
      keyedExts := keyedCutoffExtNames ()
    }
  let result ← load.catchExceptions fun _ => pure none
  loadedCacheRef.set (some result)
  return result

private def loadProofCacheOnce : IO (Option LoadedProofCache) :=
  unsafe loadProofCacheOnceUnsafe

/-- Structural syntax hash ignoring `SourceInfo` spans/positions. -/
private partial def hashSyntaxNoPos (stx : Syntax) : UInt64 :=
  match stx with
  | .missing => 0x1337
  | .atom _ val => mixHash 1 (hash val)
  | .ident _ _ val _ => mixHash 2 (hash val)
  | .node _ kind args =>
    args.foldl (init := mixHash 3 (hash kind)) fun acc a => mixHash acc (hashSyntaxNoPos a)

private def computeProofStxHash (view : DefView) (sc : Command.Scope) : UInt64 := Id.run do
  let mut h := hashSyntaxNoPos view.value
  h := mixHash h (hash sc.currNamespace)
  h := mixHash h (hash (sc.openDecls.map toString))
  h := mixHash h (hash (toString sc.opts))
  if let some doc := view.modifiers.docString? then
    h := mixHash h (hash doc.getDocString)
  h := mixHash h (if view.modifiers.isNoncomputable then 11 else 13)
  h := mixHash h (if view.modifiers.isUnsafe then 17 else 19)
  h := mixHash h (if view.modifiers.isMeta then 23 else 29)
  return h

/-- Extensions whose local entries can affect elaboration/tactics inside a proof body. -/
private def trackedProofLocalExt (ext : String) : Bool :=
  ["Lean.Meta.simpExtension", "Lean.Meta.instanceExtension", "Lean.Meta.Grind.grindExt",
   "_private.Lean.Structure.0.Lean.structureExt", "reducibilityCore",
   "Lean.defeqAttr", "Lean.backwardDefeqAttr", "_private.Lean.Namespace.0.Lean.namespacesExt",
   "Lean.Meta.Match.Extension.extension", "Lean.Meta.congrKindsExt", "Lean.Meta.congrExtension",
   "Lean.Elab.Term.elabAsElim", "Lean.Meta.Simp.simprocExtension", "Lean.Meta.Ext.extExtension",
   "Lean.aliasExtension", "Lean.classExtension", "Lean.Meta.coeDeclAttr",
   "Lean.Meta.defaultInstanceExtension", "Lean.Meta.unificationHintExtension",
   "Lean.Meta.eqnOptionsExt", "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.Structural.eqnInfoExt",
   "Lean.Elab.PartialFixpoint.eqnInfoExt", "Lean.projectionFnInfoExt", "Lean.noConfusionExt",
   "Lean.auxRecExt", "recExt", "Lean.protectedExt", "Lean.Meta.structuralRecArgPosExt",
   "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
   "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
   "Lean.Meta.Grind.normExt",
   "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt"].contains ext

/-- Declaration-intrinsic extensions whose local entries in `M` only ever attach to decls of `M`. -/
private def declIntrinsicExt (ext : String) : Bool :=
  ["_private.Lean.Structure.0.Lean.structureExt", "Lean.Meta.Match.Extension.extension",
   "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.Structural.eqnInfoExt",
   "Lean.Elab.PartialFixpoint.eqnInfoExt", "Lean.projectionFnInfoExt", "Lean.noConfusionExt",
   "Lean.auxRecExt", "recExt", "Lean.protectedExt", "Lean.Meta.structuralRecArgPosExt",
   "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
   "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"].contains ext

private def proofLocalStateExt (ext : String) : Bool :=
  ["Lean.declRangeExt", "Lean.docStringExt", "Lean.versoDocStringExt",
   "_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt",
   "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
   "Lean.IR.declMapExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt",
   "Lean.Compiler.LCNF.impureSigExt", "Lean.backwardDefeqAttr", "Lean.defeqAttr",
   "Lean.Compiler.implementedByAttr", "reducibilityCore",
   "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.Structural.eqnInfoExt",
   "Lean.Elab.PartialFixpoint.eqnInfoExt", "Lean.auxRecExt",
   "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
   "Lean.Meta.Match.Extension.extension",
   "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
   "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
   "Lean.Compiler.inlineAttrs", "Lean.Meta.completionBlackListExt",
   "Lean.Elab.Term.elabAsElim", "Lean.Meta.simpExtension",
   "Lean.Meta.simpExtension.moduleSummary", "Lean.Meta.instanceExtension",
   "Lean.Meta.instanceExtension.moduleSummary", "recExt",
   "Lean.Meta.structuralRecArgPosExt", "Lean.Compiler.LCNF.specExtension",
   "Lean.Meta.congrKindsExt", "Lean.protectedExt", "Lean.Compiler.nospecializeAttr",
   "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt", "Lean.projectionFnInfoExt",
   "Lean.noConfusionExt", "Lean.Compiler.LCNF.monoTypeExt",
   "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
   "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
   "_private.Lean.Structure.0.Lean.structureExt",
   "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
   "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt"].contains ext

private def proofReviewedExt (ext : String) : Bool :=
  proofLocalStateExt ext ||
  ext == "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt" ||
  ext == "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt" ||
  ["_private.Lean.Namespace.0.Lean.namespacesExt", "Lean.Meta.Grind.grindExt",
   "_private.Lean.ExtraModUses.0.Lean.extraModUses"].contains ext

private unsafe def computeLocalExtHashesUnsafe (env : Environment) : IO (Array (String × UInt64)) := do
  let exts ← persistentEnvExtensionsRef.get
  let mut memo ← extHashMemoRef.get
  let mut out : Array (String × UInt64) := #[]
  for ext in exts do
    let nameStr := ext.name.toString
    if trackedProofLocalExt nameStr then
      let st := (ext.toEnvExtension.getStateNoRecord (asyncMode := .local) env).state
      let addr := ptrAddrUnsafe st
      match memo[nameStr]? with
      | some (prevAddr, h, nonEmpty) =>
        if prevAddr == addr then
          if nonEmpty then out := out.push (nameStr, h)
        else
          let ents := (ext.exportEntriesFn env st).private
          if !ents.isEmpty then
            let h ← compactHash ents
            memo := memo.insert nameStr (addr, h, true)
            out := out.push (nameStr, h)
          else
            memo := memo.insert nameStr (addr, 0, false)
      | none =>
        let ents := (ext.exportEntriesFn env st).private
        if !ents.isEmpty then
          let h ← compactHash ents
          memo := memo.insert nameStr (addr, h, true)
          out := out.push (nameStr, h)
        else
          memo := memo.insert nameStr (addr, 0, false)
  extHashMemoRef.set memo
  return out

private def computeLocalExtHashes (env : Environment) : IO (Array (String × UInt64)) :=
  unsafe computeLocalExtHashesUnsafe env

private unsafe def getLocalExtraModUsesUnsafe (env : Environment) : IO (List ExtraModUse) := do
  let exts ← persistentEnvExtensionsRef.get
  for ext in exts do
    if ext.name.toString == "_private.Lean.ExtraModUses.0.Lean.extraModUses" then
      let st := (ext.toEnvExtension.getStateNoRecord (asyncMode := .local) env).state
      let pair : List ExtraModUse × EnvExtensionState := unsafeCast st
      return pair.1
  return []

private def getLocalExtraModUses (env : Environment) : IO (List ExtraModUse) :=
  unsafe getLocalExtraModUsesUnsafe env

private def computeLocalConstNamesHash (env : Environment) : UInt64 :=
  env.localConstNamesHashNoRecord

private def sameConstSig (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type &&
  match a, b with
  | .thmInfo _, .thmInfo _ | .thmInfo _, .axiomInfo _ | .axiomInfo _, .thmInfo _ => true
  | .defnInfo x, .defnInfo y => x.hints == y.hints && x.safety == y.safety
  | .axiomInfo x, .axiomInfo y => x.isUnsafe == y.isUnsafe
  | .opaqueInfo x, .opaqueInfo y => x.isUnsafe == y.isUnsafe
  | .quotInfo x, .quotInfo y => x.kind == y.kind
  | .inductInfo x, .inductInfo y =>
    x.numParams == y.numParams && x.numIndices == y.numIndices &&
    x.ctors == y.ctors && x.isRec == y.isRec && x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
    x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
    x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y =>
    x.numParams == y.numParams && x.numIndices == y.numIndices &&
    x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k &&
    x.isUnsafe == y.isUnsafe && x.rules.length == y.rules.length &&
    (x.rules.zip y.rules).all fun (r1, r2) => r1.ctor == r2.ctor && r1.nfields == r2.nfields && r1.rhs == r2.rhs
  | _, _ => false

private def sameConstFull (a b : ConstantInfo) : Bool :=
  sameConstSig a b &&
  match a, b with
  | .defnInfo x, .defnInfo y => x.value == y.value
  | .opaqueInfo x, .opaqueInfo y => x.value == y.value
  | .thmInfo x, .thmInfo y => x.value == y.value
  | .thmInfo _, .axiomInfo _ | .axiomInfo _, .thmInfo _ => false
  | _, _ => true

private def lookupExtHash (arr : Array (String × UInt64)) (ext : String) : UInt64 := Id.run do
  for (k, v) in arr do
    if k == ext then return v
  return 0

private def isLazyRealizedName (env : Environment) (n : Name) : Bool :=
  let envPriv := env.setExporting false
  if isReservedName envPriv n || isReservedName env n then true
  else
    match n with
    | .str p s =>
      if (s.startsWith "eq_" || s.startsWith "congr_eq_" || s == "splitter" || s == "eq_def" || s == "eq_unfold") &&
          (envPriv.findLocalAsyncNoRecord? p).isSome then
        true
      else if s.startsWith "_sparseCasesOn" || s.startsWith "_arg_pusher" then
        isReservedName envPriv p || isReservedName env p ||
        match p with
        | .str pp ps =>
          (ps.startsWith "eq_" || ps.startsWith "congr_eq_" || ps == "splitter") &&
            (envPriv.findLocalAsyncNoRecord? pp).isSome
        | _ => false
      else false
    | _ => false

private def proofReadsUnaffectedReason (cache : LoadedProofCache) (env : Environment)
    (curLocalConstNamesHash : UInt64) (curLocalExtHashes : Array (String × UInt64))
    (saved : SavedProofEntry) : Option String := Id.run do
  let diff := cache.importDiff
  for (kindU8, eidU8, name) in saved.reads do
    let k := kindU8.toNat
    let keyStr := name.toString
    -- 1. Check against changed-import diff
    let impOk := match k with
      | 0 | 1 | 7 | 26 => !diff.sigChanged.contains keyStr
      | 2 | 5 => !(diff.sigChanged.contains keyStr || diff.infoChanged.contains keyStr)
      | 3 | 6 | 20 => !(diff.sigChanged.contains keyStr || diff.infoChanged.contains keyStr || diff.bodyChanged.contains keyStr)
      | 4 => !diff.extWholeChanged.contains keyStr
      | 9 => diff.syntaxOnly.contains keyStr ||
          (diff.changedMods.isEmpty && (env.findLocalAsyncNoRecord? name).isNone && !cache.prevConsts.contains name)
      | 13 =>
        match cache.keyedExts[eidU8.toNat]? with
        | some ext => !diff.extKeysChanged.contains (ext, keyStr)
        | none => false
      | 11 =>
        !(diff.extKeysChanged.contains ("Lean.Meta.instanceExtension", keyStr) ||
          diff.extKeysChanged.contains ("Lean.Meta.instanceExtension", "_discr_star"))
      | 15 =>
        match name with
        | .str _ owner =>
          if diff.localModules.contains owner then
            diff.isolatedInitializers.contains owner && !diff.changedMods.contains owner
          else true
        | _ => false
      | 16 => !diff.localModules.contains keyStr
      | 17 =>
        match name with
        | .str mod extStr => !diff.changedOwnerExts.contains (mod.toString, extStr)
        | _ => false
      | 18 | 22 =>
        if proofLocalStateExt keyStr ||
            (k == 22 && (keyStr == "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt" ||
              keyStr == "_private.Lean.ExtraModUses.0.Lean.extraModUses")) then true
        else !diff.extWholeChanged.contains keyStr
      | 19 => !diff.extKeysChanged.contains ("_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt", keyStr)
      | 23 => !diff.extKeysChanged.contains ("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt", keyStr)
      | 24 => !((keyStr == "[anonymous]" && diff.anyNameChanged) || diff.changedSuffixes.contains keyStr)
      | 25 => if proofReviewedExt keyStr then true else !diff.extWholeChanged.contains keyStr
      | 12 | 14 => true
      | _ => false
    if !impOk then return some s!"imp k={k} eid={eidU8} name={keyStr}"

    -- 2. Check against local declarations/extensions in THIS module before this theorem
    let isSelfConst := name == saved.declName || saved.auxNames.contains name
    match k with
    | 0 | 1 | 7 | 26 =>
      if !isSelfConst then
        let curC? := env.findLocalAsyncNoRecord? name
        let oldC? := cache.prevConsts[name]?
        match curC?, oldC? with
        | none, none => pure ()
        | none, some _ =>
          -- Lazy on-demand realization (e.g. `foo.eq_1`, `foo.match_1.splitter`, `._sparseCasesOn_N`)
          -- not yet realized; its base decl is checked separately in `saved.reads`, and `addDecl` re-verifies against it.
          if !isLazyRealizedName env name then return some s!"loc-sig none/some k={k} name={keyStr}"
        | some ac, some c2 =>
          if ac.kind == .thm then
            match c2 with
            | .thmInfo _ | .axiomInfo _ =>
              let sv := ac.toConstantVal
              if sv.levelParams != c2.levelParams || sv.type != c2.type then return some s!"loc-thm-sig k={k} name={keyStr}"
            | _ => return some s!"loc-thm-kind k={k} name={keyStr}"
          else if !sameConstSig ac.toConstantInfo c2 then
            return some s!"loc-sig-diff k={k} name={keyStr}"
        | _, _ => return some s!"loc-sig-some/none k={k} name={keyStr}"
    | 2 | 5 =>
      if !isSelfConst then
        let curC? := env.findLocalAsyncNoRecord? name
        let oldC? := cache.prevConsts[name]?
        match curC?, oldC? with
        | none, none => pure ()
        | none, some _ =>
          if !isLazyRealizedName env name then return some s!"loc-info none/some k={k} name={keyStr}"
        | some ac, some c2 =>
          if ac.kind == .thm then
            match c2 with
            | .thmInfo _ | .axiomInfo _ =>
              let sv := ac.toConstantVal
              if sv.levelParams != c2.levelParams || sv.type != c2.type then return some s!"loc-info-thm-sig k={k} name={keyStr}"
            | _ => return some s!"loc-info-thm-kind k={k} name={keyStr}"
          else if !sameConstFull ac.toConstantInfo c2 then
            return some s!"loc-info-full-diff k={k} name={keyStr}"
        | _, _ => return some s!"loc-info-some/none k={k} name={keyStr}"
    | 3 | 6 | 20 =>
      if !isSelfConst then
        let curC? := env.findLocalAsyncNoRecord? name
        let oldC? := cache.prevConsts[name]?
        match curC?, oldC? with
        | none, none => pure ()
        | none, some _ =>
          if !isLazyRealizedName env name then return some s!"loc-val none/some k={k} name={keyStr}"
        | some ac, some c2 =>
          if ac.kind == .thm then return some s!"loc-val-thm k={k} name={keyStr}"
          if !sameConstFull ac.toConstantInfo c2 then return some s!"loc-val-diff k={k} name={keyStr}"
        | _, _ => return some s!"loc-val-some/none k={k} name={keyStr}"
    | 11 =>
      if lookupExtHash curLocalExtHashes "Lean.Meta.instanceExtension" !=
          lookupExtHash saved.localExtHashes "Lean.Meta.instanceExtension" then
        return some "loc-inst"
    | 13 =>
      let some ext := cache.keyedExts[eidU8.toNat]? | return some s!"loc-k13-bad-eid {eidU8}"
      let baseExt := if ext.startsWith "Lean.Meta.simpExtension." then "Lean.Meta.simpExtension" else ext
      if trackedProofLocalExt baseExt then
        let curH := lookupExtHash curLocalExtHashes baseExt
        let oldH := lookupExtHash saved.localExtHashes baseExt
        if curH != oldH then
          -- For declaration-intrinsic extensions, local entries in `M` never affect imported decls.
          if declIntrinsicExt baseExt &&
              (env.findLocalAsyncNoRecord? name).isNone && !(cache.prevConsts.contains name) then
            pure ()
          else
            return some s!"loc-k13 ext={baseExt} name={keyStr}"
    | 18 | 22 =>
      if trackedProofLocalExt keyStr then
        if lookupExtHash curLocalExtHashes keyStr != lookupExtHash saved.localExtHashes keyStr then
          return some s!"loc-k{k} ext={keyStr}"
    | 24 =>
      if curLocalConstNamesHash != saved.localConstNamesHash then
        return some "loc-k24"
    | _ => pure ()
  return none

def saveProofCache (path : System.FilePath) : IO Unit := do
  unless recordReadsEnabled do return
  let entries ← newEntriesMutex.atomically do
    let es ← get
    set (#[] : Array SavedProofEntry)
    return es
  if (← IO.getEnv "LEAN_PROOF_CACHE_STATS").isSome then
    let reused ← reusedCountRef.get
    IO.eprintln s!"[proof-cache] {path}: reused={reused} total={entries.size}"
  let bytes := encodeSavedEntries entries
  IO.FS.writeBinFile path bytes

end ProofCache

def elabMutualDef (vars : Array Expr) (sc : Command.Scope) (views : Array DefView) : TermElabM Unit :=
  if isExample views then
    withoutModifyingEnv do
      -- save correct environment in info tree
      withSaveInfoContext do
        try
          go
        finally
          reportDiag -- else wouldn't survive `withoutModifyingEnv`
  else
    go
where
  go := do
    let bodyPromises ← views.mapM fun _ => IO.Promise.new
    let tacPromises ← views.mapM fun _ => IO.Promise.new
    let expandedDeclIds ← views.mapM fun view => withRef view.headerRef do
      Term.expandDeclId (← getCurrNamespace) (← getLevelNames) view.declId view.modifiers
    for view in views, declId in expandedDeclIds do
      -- Add tags early so elaboration can access them
      match view.modifiers.computeKind with
      | .meta          => modifyEnv (markMeta · declId.declName)
      | .noncomputable => modifyEnv (addNoncomputable · declId.declName)
      | .regular       => pure ()
    withExporting (isExporting :=
      -- `example`s are always private unless explicitly marked `public`
      -- (it would be more consistent to give them a private name as well but that exposes that
      -- encoded name in e.g. kernel errors where it's hard to replace it)
      views.any (fun view => view.kind != .example || view.modifiers.isPublic) &&
      expandedDeclIds.any (!isPrivateName ·.declName)) do
    withSaveInfoContext do  -- save adjusted env in info tree
    let headers ← elabHeaders views expandedDeclIds bodyPromises tacPromises
    let headers ← levelMVarToParamHeaders views headers
    for header in headers do
      let info : DeclValueInfo := { header with isProof := (← isProp header.type) }
      pushInfoLeaf <| .ofCustomInfo { stx := header.value, value := .mk info }

    -- Now that we have elaborated types, default data instances to `[instance_reducible]`. This
    -- should happen before attribute application as `[instance]` will check for it.
    for header in headers do
      if !header.modifiers.anyAttr (·.name matches `reducible | `instance_reducible | `implicit_reducible | `irreducible) then
        if header.kind == .instance then
          if !(← isProp header.type) then
            setReducibilityStatus header.declName .instanceReducible

    if let (#[view], #[declId]) := (views, expandedDeclIds) then
      if Elab.async.get (← getOptions) && view.kind.isTheorem &&
          !deprecated.oldSectionVars.get (← getOptions) &&
          -- holes in theorem types is not a fatal error, but it does make parallelism impossible
          !headers[0]!.type.hasMVar then
        elabAsync headers[0]! view declId
      else elabSync headers
    else elabSync headers

    -- Warn about class-typed `def`s that aren't marked with a reducibility attribute.
    -- This check runs after elaboration so that attributes applied by other attributes
    -- (e.g. `to_additive (attr := implicit_reducible)`) are accounted for.
    for header in headers do
      if header.kind == .def then
        if warn.classDefReducibility.get (← getOptions) &&
            (← isClass? header.type).isSome /-TODO-/ &&
            !header.type.getForallBody.getAppFn.constName? matches ``Decidable | ``DecidableEq | ``Setoid then
          let status ← getReducibilityStatus header.declName
          if status == .semireducible then do
            logWarning m!"Definition `{header.declName}` of class type is semireducible. \
Most type class instances should be instance-reducible, so consider marking this
definition with `@[instance_reducible]`. If it is intentionally semireducible, \
this warning can be disabled with `set_option warn.classDefReducibility false`."
    for view in views, declId in expandedDeclIds do
      -- NOTE: this should be the full `ref`, and thus needs to be done after any snapshotting
      -- that depends only on a part of the ref
      addDeclarationRangesForBuiltin declId.declName view.modifiers.stx view.ref
  elabSync headers := do
    finishElab headers
    processDeriving headers
  elabAsync header view declId := do
    assert! view.kind.isTheorem
    let env ← getEnv
    let env :=
      if env.header.isModule && !isPrivateName declId.declName then
        recordOriginalConstKind env declId.declName .thm
      else env
    let async ← env.addConstAsync declId.declName .thm
      (exportedKind? :=
        guard (!isPrivateName declId.declName || (← ResolveName.backward.privateInPublic.getM)) *>
        some .axiom)
    setEnv async.mainEnv

    -- TODO: parallelize header elaboration as well? Would have to refactor auto implicits catch,
    -- makes `@[simp]` etc harder?

    -- commit signature; take level params from type only
    let (sigLevelParams, sigType) ← withHeaderSecVars vars sc #[header] fun vars => do
      let type ← mkForallFVars vars header.type
      let allUserLevelNames := getAllUserLevelNames #[header]
      let type ← withLevelNames allUserLevelNames <| levelMVarToParam type
      -- NOTE: instantiation must happen after `levelMVarToParam`, otherwise there can be
      -- normalization differences to the corresponding code in `finishElab`
      let type ← instantiateMVars type

      -- in the case of theorems, the decl level params are those of the header
      let mut s : CollectLevelParams.State := {}
      s := collectLevelParams s type
      let scopeLevelNames ← getLevelNames
      let levelParams ← IO.ofExcept <| sortDeclLevelParams scopeLevelNames allUserLevelNames s.params

      let type ← if cleanup.letToHave.get (← getOptions) then
        withRef header.declId <| Meta.letToHave type
      else
        pure type

      async.commitSignature { name := header.declName, levelParams, type }
      return (levelParams, type)

    -- attributes should be applied on the main thread; see below
    -- save before clearing so the deprecation-silencing wrap below can still see `@[deprecated]`
    let oldAttrs := header.modifiers.attrs
    let header := { header with modifiers.attrs := #[] }

    -- insert a hole for the proof info trees in the main info tree
    let infoHole ← mkFreshMVarId
    let infoPromise ← IO.Promise.new
    modifyInfoState fun s => { s with
      trees := s.trees.push <| .hole infoHole
      lazyAssignment := s.lazyAssignment.insert infoHole <| infoPromise.resultD default
    }

    let proofReuseMeta? : Option (UInt64 × UInt64 × Array (String × UInt64) × Option ProofCache.LoadedProofCache) ←
      if recordReadsEnabled && view.deriving?.isNone &&
          !(← getOptions).getBool `linter.unusedVariables.analyzeTactics false then
        let stxHash := ProofCache.computeProofStxHash view sc
        let localNamesHash := ProofCache.computeLocalConstNamesHash async.asyncEnv
        let localExtHashes ← ProofCache.computeLocalExtHashes async.asyncEnv
        let cache? ← ProofCache.loadProofCacheOnce
        pure <| some (stxHash, localNamesHash, localExtHashes, cache?)
      else
        pure none

    -- now start new thread for body elaboration, then nested thread for kernel checking
    let cancelTk ← IO.CancelToken.new
    let act ←
      -- NOTE: We must set the decl name before going async to ensure that the `auxDeclNGen` is
      -- forked correctly.
      withDeprecationContextFromAttrs oldAttrs do
      withDeclName header.declName do
      wrapAsyncAsSnapshot (desc := s!"elaborating proof of {declId.declName}")
        (cancelTk? := cancelTk) fun _ => do profileitM Exception "elaboration" (← getOptions) do
      setEnv async.asyncEnv
      let mut reused := false
      if let some (stxHash, localNamesHash, localExtHashes, some cache) := proofReuseMeta? then
        let dbg := (← IO.getEnv "LEAN_PROOF_CACHE_DEBUG").isSome
        if let some saved := cache.entries[header.declName]? then
          if saved.stxHash == stxHash then
            if let some (.thmInfo oldVal) := cache.prevConsts[header.declName]? then
              if oldVal.levelParams == sigLevelParams && oldVal.type == sigType then
                match ProofCache.proofReadsUnaffectedReason cache async.asyncEnv localNamesHash localExtHashes saved with
                | some reason =>
                  if dbg then IO.eprintln s!"[proof-miss] {header.declName}: {reason}"
                | none =>
                  let auxInfos? : Option (Array ConstantInfo) := Id.run do
                    let mut acc := Array.emptyWithCapacity saved.auxNames.size
                    for an in saved.auxNames do
                      match cache.prevConsts[an]? with
                      | some (ci@(.thmInfo _)) => acc := acc.push ci
                      | some (ci@(.defnInfo dv)) =>
                        if dv.all.length == 1 then acc := acc.push ci else return none
                      | _ => return none
                    return some acc
                  if let some auxInfos := auxInfos? then
                    try
                      let docCtx := (← getLCtx, ← getLocalInstances)
                      -- Realize any reserved names (e.g. `foo.eq_1`, `foo.match_1.splitter`, `._sparseCasesOn_N`)
                      -- referenced by the cached proof or its aux declarations before `addDecl`.
                      -- Run inside `withoutExporting (when := true)` matching `finishElab`, so private local
                      -- constants are visible to `curEnv.contains` and equation realizations see unexposed bodies.
                      withoutExporting (when := true) do
                        let auxSet : Std.HashSet Name := saved.auxNames.foldl (init := {}) (·.insert ·)
                        let curEnv ← getEnv
                        let collectMissing (e : Expr) (acc : Array Name × Std.HashSet Name) :
                            Array Name × Std.HashSet Name :=
                          e.foldConsts acc fun c (arr, s) =>
                            if c == header.declName || auxSet.contains c || s.contains c ||
                                curEnv.contains (skipRealize := true) c then
                              (arr, s)
                            else
                              (arr.push c, s.insert c)
                        let mut ms : Array Name × Std.HashSet Name := (#[], {})
                        -- First replay all realized constants that `finishElab` originally realized
                        -- (preserving the exact `.olean` / `.ir` realized-constant set so downstream
                        -- module-level cutoff never sees spurious dropped realizations!).
                        for rn in saved.realizedNames do
                          if !ms.2.contains rn && !curEnv.contains (skipRealize := true) rn then
                            ms := (ms.1.push rn, ms.2.insert rn)
                        for ci in auxInfos do
                          ms := collectMissing ci.type ms
                          match ci with
                          | .thmInfo av => ms := collectMissing av.value ms
                          | .defnInfo dv => ms := collectMissing dv.value ms
                          | _ => pure ()
                        ms := collectMissing oldVal.value ms
                        for c in ms.1 do
                          unless (← getEnv).containsOnBranch c do
                            executeReservedNameAction c
                          if !(← getEnv).containsOnBranch c then
                            match c with
                            | .str p s =>
                              if s.startsWith "_sparseCasesOn" || s.startsWith "_arg_pusher" then
                                executeReservedNameAction p
                                if !(← getEnv).containsOnBranch c then
                                  if let .str pp _ := p then
                                    if ← Meta.isMatcher pp then
                                      discard <| Meta.Match.getEquationsFor pp
                              else if (s.startsWith "eq_" || s == "splitter") then
                                if ← Meta.isMatcher p then
                                  discard <| Meta.Match.getEquationsFor p
                            | _ => pure ()
                          if !(← getEnv).containsOnBranch c then
                            withExporting (isExporting := !isPrivateName c) <| executeReservedNameAction c
                          unless (← getEnv).containsOnBranch c do
                            throwError "failed to realize referenced constant {c}"
                        for ci in auxInfos do
                          match ci with
                          | .thmInfo av =>
                            addDecl (.thmDecl {
                              name := av.name, levelParams := av.levelParams
                              type := av.type, value := av.value, all := av.all
                            })
                          | .defnInfo dv =>
                            addDecl (.defnDecl {
                              name := dv.name, levelParams := dv.levelParams
                              type := dv.type, value := dv.value
                              hints := dv.hints, safety := dv.safety, all := dv.all
                            })
                          | _ => throwError "unexpected aux constant kind"
                        for u in saved.extraModUses do
                          withExporting (isExporting := u.isExported) <| recordExtraModUse u.module u.isMeta
                        let cachedPreDef : PreDefinition := {
                          ref := header.ref
                          kind := header.kind
                          levelParams := sigLevelParams
                          modifiers := header.modifiers
                          declName := header.declName
                          binders := view.binders
                          type := sigType
                          value := oldVal.value
                          termination := TerminationHints.none
                        }
                        addNonRec docCtx cachedPreDef (isRecursive := saved.isRec) (abstractProofs := false)
                      withHeaderSecVars (check := false) vars sc #[header] fun secVars => do
                        forallBoundedTelescope header.type header.numParams (cleanupAnnotations := true) fun xs _ => do
                          withSaveInfoContext do
                            for h : i in *...header.binderIds.size do
                              addLocalVarInfo header.binderIds[i] xs[header.numParams - header.binderIds.size + i]!
                            let bodyVal := oldVal.value.beta (secVars ++ xs)
                            pushInfoLeaf <| mkBodyInfo header.value (some bodyVal)
                      ProofCache.replayProofReads saved.reads
                      let updated : ProofCache.SavedProofEntry := {
                        saved with
                        localConstNamesHash := localNamesHash
                        localExtHashes := localExtHashes
                      }
                      ProofCache.newEntriesMutex.atomically (modify (·.push updated))
                      ProofCache.reusedCountRef.modify (· + 1)
                      reused := true
                    catch ex =>
                      if dbg then
                        IO.eprintln s!"[proof-miss] {header.declName}: exception {← ex.toMessageData.toString}"
                      setEnv async.asyncEnv
                      reused := false
                  else if dbg then
                    IO.eprintln s!"[proof-miss] {header.declName}: auxInfos missing"
              else if dbg then
                IO.eprintln s!"[proof-miss] {header.declName}: sig mismatch"
            else if dbg then
              IO.eprintln s!"[proof-miss] {header.declName}: prevConsts missing"
          else if dbg then
            IO.eprintln s!"[proof-miss] {header.declName}: stxHash mismatch"
        else if dbg then
          IO.eprintln s!"[proof-miss] {header.declName}: not in preads"
      try
        if !reused then
          let beforeMsgCount := (← getThe Core.State).messages.unreported.size
          let beforeConstsSize := async.asyncEnv.localAsyncConstsSize
          let beforeUses ← if proofReuseMeta?.isSome then ProofCache.getLocalExtraModUses async.asyncEnv else pure []
          if proofReuseMeta?.isSome then
            ProofCache.proofReadsBegin
          try
            finishElab #[header]
          finally
            if let some (stxHash, localNamesHash, localExtHashes, _) := proofReuseMeta? then
              let capturedReads ← ProofCache.proofReadsEnd
              let envAfter ← getEnv
              let afterMsgCount := (← getThe Core.State).messages.unreported.size
              if afterMsgCount == beforeMsgCount then
                let declPrefix := privateToUserName header.declName
                let addedConsts := envAfter.localAddedConstsSince beforeConstsSize
                let mut hasMainThm := false
                let mut ok := true
                let isRec ← isRecursiveDefinition header.declName
                let mut auxNames : Array Name := #[]
                let mut realizedNames : Array Name := #[]
                for ci in addedConsts do
                  if ci.name == header.declName then
                    match ci with
                    | .thmInfo _ => hasMainThm := true
                    | _ => ok := false
                  else if declPrefix.isPrefixOf (privateToUserName ci.name) then
                    let hasPublicRealizeSuffix := match ci.name with
                      | .str _ s => s == "splitter" || s.startsWith "_sparseCasesOn" ||
                                    s.startsWith "congr_eq_" || s == "else_eq"
                      | _ => false
                    if hasPublicRealizeSuffix then
                      ok := false
                    else
                      match ci with
                      | .thmInfo _ => auxNames := auxNames.push ci.name
                      | .defnInfo dv =>
                        if dv.all.length == 1 then auxNames := auxNames.push ci.name else ok := false
                      | _ => ok := false
                  else
                    -- Realized constant outside `declPrefix` (e.g. `foo.eq_1`, `foo.match_1.splitter`).
                    -- Skip sub-helpers (`_sparseCasesOn_*`, `_arg_pusher`, `else_eq`) generated automatically
                    -- when their parent `.splitter`/`.congr_eq_*` is realized.
                    let isSubHelper := match ci.name with
                      | .str _ s => s.startsWith "_sparseCasesOn" || s.startsWith "_arg_pusher" || s == "else_eq"
                      | _ => false
                    if !isSubHelper then
                      realizedNames := realizedNames.push ci.name
                if hasMainThm && ok then
                  let afterUses ← ProofCache.getLocalExtraModUses envAfter
                  let mut newUses : Array ExtraModUse := #[]
                  for u in afterUses do
                    if !beforeUses.contains u then
                      newUses := newUses.push u
                  newUses := newUses.reverse
                  let entry : ProofCache.SavedProofEntry := {
                    declName := header.declName
                    isRec := isRec
                    stxHash := stxHash
                    localConstNamesHash := localNamesHash
                    localExtHashes := localExtHashes
                    auxNames := auxNames
                    realizedNames := realizedNames
                    extraModUses := newUses
                    reads := capturedReads
                  }
                  ProofCache.newEntriesMutex.atomically (modify (·.push entry))
      finally
        reportDiag
        -- must introduce node to fill `infoHole` with multiple info trees
        let info := .ofCustomInfo { stx := header.value, value := .mk (α := AsyncBodyInfo) {} }
        let ctx ← CommandContextInfo.save
        infoPromise.resolve <| .context (.commandCtx ctx) <| .node info (← getInfoTrees)
      async.commitConst (← getEnv)
      processDeriving #[header]
      async.commitCheckEnv (← getEnv)
    Core.logSnapshotTask { stx? := none, task := (← BaseIO.asTask (act ())), cancelTk? := cancelTk }
    -- Also add explicit snapshot task for showing progress of kernel checking; `addDecl` does not
    -- do this by default
    Core.logSnapshotTask { stx? := none, cancelTk? := none, task := (← getEnv).checked.map fun _ =>
      default
    }
    withDeprecationContextFromAttrs view.modifiers.attrs do
      applyAttributesAt declId.declName view.modifiers.attrs .afterTypeChecking
      applyAttributesAt declId.declName view.modifiers.attrs .afterCompilation
  finishElab headers := withFunLocalDecls headers fun funFVars => do
    let env ← getEnv
    let inExposeSection := sc.attrs.any (· matches `(attrInstance| expose))
    -- Determine whether each header would be exposed without any explicit `@[expose]`/`@[no_expose]`
    let wouldBeExposed ← headers.mapM fun header => do
      if header.kind == .abbrev then return true
      if header.kind == .instance then
        if !(← isProp header.type) then return true
      if header.kind == .def && (!header.modifiers.isMeta || sc.isMeta) && inExposeSection then return true
      return false
    let hasExpose (header : DefViewElabHeader) := header.modifiers.attrs.any (·.name == `expose)
    let hasNoExpose (header : DefViewElabHeader) := header.modifiers.attrs.any (·.name == `no_expose)

    let opts ← getOptions
    let warnExposeOnPrivate := warn.exposeOnPrivate.get opts
    let warnRedundantExpose := warn.redundantExpose.get opts
    for header in headers, exposed in wouldBeExposed do
      for attr in header.modifiers.attrs do
        -- skip macro-generated attributes
        unless attr.stx.getHeadInfo matches .original .. do continue
        match attr.name with
        | `expose =>
          if warnExposeOnPrivate && env.header.isModule && !env.isExporting then
            logWarningAt attr.stx m!"Redundant `[expose]` attribute, it is meaningful on public \
              definitions only"
          if warnRedundantExpose then
            if !env.header.isModule then
              logWarningAt attr.stx m!"`@[expose]` has no effect outside a `module` file"
            else if env.isExporting && exposed then
              logWarningAt attr.stx m!"`@[expose]` has no effect; this declaration would be exposed by default"
        | `no_expose =>
          if warnRedundantExpose then
            if !env.header.isModule then
              logWarningAt attr.stx m!"`@[no_expose]` has no effect outside a `module` file"
            else if env.isExporting && !exposed && !hasExpose header then
              logWarningAt attr.stx m!"`@[no_expose]` has no effect; this declaration would not \
                be exposed by default"
        | _ => pure ()

    withoutExporting (when :=
      (← (headers.zip wouldBeExposed).allM (fun (header, exposed) => do
        if hasNoExpose header then return true
        if exposed || hasExpose header then return false
        return true))) do

    -- Never export private decls from theorem bodies to make sure they stay irrelevant for rebuilds
    withOptions (fun opts =>
      if headers.any (·.kind.isTheorem) then ResolveName.backward.privateInPublic.set opts false else opts) do
    withSaveInfoContext do  -- save adjusted env in info tree
    let headers := headers.map fun header =>
      { header with modifiers.attrs := header.modifiers.attrs.filter (!·.name ∈ [`expose, `no_expose]) }
    let values ← try
      let values ← elabFunValues headers vars sc
      Term.synthesizeSyntheticMVarsNoPostponing
      values.mapM (instantiateMVarsProfiling ·)
    catch ex =>
      logException ex
      headers.mapM fun header => withRef header.declId <| mkLabeledSorry header.type (synthetic := true) (unique := true)
    let headers ← headers.mapM instantiateMVarsAtHeader
    let letRecsToLift ← getLetRecsToLift
    let letRecsToLift ← letRecsToLift.mapM instantiateMVarsAtLetRecToLift
    checkLetRecsToLiftTypes funFVars letRecsToLift
    -- At this point, all metavariables except for letrec auxiliary variables and `?hole`s
    -- introduced by the user should be assigned.
    -- Hence we solve the remaining ones using `where ... finally`.
    let exprsWithHoles := letRecsToLift.foldl (init := Std.HashMap.emptyWithCapacity headers.size) fun acc l =>
      let ewh : ExprWithHoles := { ref := l.ref, expr := l.val }
      if let some parentName := l.parentName? then
        acc.alter parentName (fun | none => some #[ewh] | some ewhs => some (ewhs.push ewh))
      else -- no parentName => no holes filled
        acc
    for header in headers, value in values do
      let whereFinally ← declValToWhereFinally header.value
      let exprsWithHoles := (exprsWithHoles.getD header.declName #[]).push { ref := header.ref, expr := value }
      fillHolesFromWhereFinally header.declName exprsWithHoles whereFinally header.modifiers.attrs
    -- Compilation should take place without unused section vars, but all section vars should be
    -- present when elaborating documentation.
    let docCtx := (← getLCtx, ← getLocalInstances)
    (if headers.all (·.kind.isTheorem) && !deprecated.oldSectionVars.get (← getOptions) then
       -- do not repeat checks already done in `elabFunValues`
       withHeaderSecVars (check := false) vars sc headers
     else withUsed vars headers values letRecsToLift) fun vars => do
      let preDefs ← MutualClosure.main vars headers funFVars values letRecsToLift
      -- If there are any unassigned mvars left, they are errors. Check in `addPreDefinitions`.
      -- Be aware that delayed assignments `?m := fun ... f => ?n ... f` in a let-recs `f` are even
      -- ill-scoped after lifting `f` to a constant! Any attempt to interact with `?m` likely results
      -- in `unknown free variable '...'` errors.
      checkAllDeclNamesDistinct preDefs
      for preDef in preDefs do
        trace[Elab.definition] "{preDef.declName} : {preDef.type} :=\n{preDef.value}"
      let allUserLevelNames := getAllUserLevelNames headers
      let preDefs ← withLevelNames allUserLevelNames <| levelMVarToParamTypesPreDecls preDefs
      let preDefs ← instantiateMVarsAtPreDecls preDefs
      let preDefs ← shareCommonPreDefs preDefs
      let scopeLevelNames ← getLevelNames
      let preDefs ← fixLevelParams preDefs scopeLevelNames allUserLevelNames
      for preDef in preDefs do
        trace[Elab.definition] "after eraseAuxDiscr, {preDef.declName} : {preDef.type} :=\n{preDef.value}"
      addPreDefinitions docCtx preDefs
    for view in views, funFVar in funFVars do
      addLocalVarInfo view.declId funFVar

  processDeriving (headers : Array DefViewElabHeader) := do
    for header in headers, view in views do
      if let some classStxs := view.deriving? then
        for classStx in classStxs do
          let view ← DerivingClassView.ofSyntax ⟨classStx⟩
          withRef classStx <| withLogging <| withLCtx {} {} do
            /-
            Assumption: users intend delta deriving to apply to the body of a definition, even if in the source code
            the function is written as a lambda expression.
            Furthermore, we don't use `forallTelescope` because users want to derive instances for monads.

            We enter the local context of this body, which is where `classStx` will be elaborated.

            Small complication: we don't know the correlation between the section variables
            and the parameters in the declaration, so for now we do not allow `classStx`
            to refer to section variables that were not included.
            -/
            let info ← withoutExporting <| getConstInfo header.declName
            lambdaTelescope info.value! fun xs _ => do
              let decl := mkAppN (.const header.declName (info.levelParams.map mkLevelParam)) xs
              processDefDeriving view decl

/--
Logs a snapshot task that waits for the entire snapshot tree in `defsParsedSnap` and then logs a
`goalsAccomplished` silent message for theorems and `Prop`-typed examples if the entire mutual block
is error-free and contains no syntactical `sorry`s.
-/
private def logGoalsAccomplishedSnapshotTask (views : Array DefView)
    (defsParsedSnap : DefsParsedSnapshot) : TermElabM Unit := do
  if ! Lean.Elab.inServer.get (← getOptions) then
    -- Skip 'goals accomplished' task if we are on the command line.
    -- These messages are only used in the language server.
    return
  -- make sure we don't accidentally keep any nested promises alive that would otherwise
  -- auto-resolve to `none`
  let views := views.map fun view => (view.ref, view.kind)
  let currentLog ← Core.getMessageLog
  let snaps := #[SnapshotTask.finished none (toSnapshotTree defsParsedSnap)] ++
    (← getThe Core.State).snapshotTasks
  let tree := SnapshotTree.mk { diagnostics := .empty } snaps
  let logGoalsAccomplishedAct ← Term.wrapAsyncAsSnapshot (cancelTk? := none) fun () => do
    -- NOTE: `waitAll` below ensures `getAll` will not block here
    let logs := tree.getAll.map (·.diagnostics.msgLog) |>.push currentLog
    let hasErrorOrSorry := logs.any fun log =>
      log.reportedPlusUnreported.any fun msg =>
        msg.severity matches .error || msg.data.hasTag (· == `hasSorry)
    if hasErrorOrSorry then
      return
    for d in defsParsedSnap.defs, (ref, kind) in views do
      let logGoalsAccomplished :=
        let msgData := .tagged `goalsAccomplished m!"Goals accomplished!"
        logAt ref msgData (severity := .information) (isSilent := true)
      match kind with
      | .theorem =>
        logGoalsAccomplished
      | .example =>
        let some processedSnap := d.headerProcessedSnap.get
          | continue
        if ! (← isProp processedSnap.view.type) then
          continue
        logGoalsAccomplished
      | _ => continue
  let logGoalsAccomplishedTask ← BaseIO.mapTask (t := ← tree.waitAll) logGoalsAccomplishedAct
  Core.logSnapshotTask {
    stx? := none
    reportingRange := .skip
    task := logGoalsAccomplishedTask
    cancelTk? := none
  }

end Term
namespace Command

def elabMutualDef (ds : Array Syntax) : CommandElabM Unit := do
  let opts ← getOptions
  let headerPromises ← ds.mapM fun _ => IO.Promise.new
  let snap? := (← read).snap?
  let mut views := #[]
  let mut defs := #[]
  let mut reusedAllHeaders := true
  for h : i in *...ds.size, headerPromise in headerPromises do
    let d := ds[i]
    let modifiers ← elabModifiers ⟨d[0]⟩ (isExample := d[1].isOfKind ``Parser.Command.example)
    if ds.size > 1 && modifiers.isNonrec then
      throwErrorAt d "invalid use of 'nonrec' modifier in 'mutual' block"
    let mut view ←
      withExporting (isExporting := modifiers.visibility.isInferredPublic (← getEnv)) do
        mkDefView modifiers d[1]
    if view.kind != .example && view.value matches `(declVal| := rfl) then
      view := view.markDefEq
    let fullHeaderRef := mkNullNode #[d[0], view.headerRef]
    if let some snap := snap? then
      view := { view with headerSnap? := some {
        old? := do
          -- transitioning from `Context.snap?` to `DefView.headerSnap?` invariant: if the
          -- elaboration context and state are unchanged, and the syntax of this as well as all
          -- previous headers is unchanged, then the elaboration result for this header (which
          -- includes state from elaboration of previous headers!) should be unchanged.
          guard reusedAllHeaders
          let old ← snap.old?
          -- blocking wait, `HeadersParsedSnapshot` (and hopefully others) should be quick
          let old ← old.val.get.toTyped? DefsParsedSnapshot
          let oldParsed ← old.defs[i]?
          guard <| fullHeaderRef.eqWithInfoAndTraceReuse opts oldParsed.fullHeaderRef
          -- no syntax guard to store, we already did the necessary checks
          return ⟨.missing, oldParsed.headerProcessedSnap⟩
        new := headerPromise
      } }
      if snap.old?.isSome && (view.headerSnap?.bind (·.old?)).isNone then
        snap.old?.forM (·.val.cancelRec)
      let cancelTk? := (← read).cancelTk?
      defs := defs.push {
        fullHeaderRef
        headerProcessedSnap := { stx? := d, task := headerPromise.resultD default, cancelTk? }
      }
      reusedAllHeaders := reusedAllHeaders && view.headerSnap?.any (·.old?.isSome)
    views := views.push view
  let defsParsedSnap := { defs, diagnostics := .empty : DefsParsedSnapshot }
  if let some snap := snap? then
    -- no non-fatal diagnostics at this point
    snap.new.resolve <| .ofTyped defsParsedSnap
  let sc ← getScope
  -- use hash of all names as stable quot context
  withInitQuotContext (some (hash (views.map (·.declId[0].getId)))) do
  runTermElabM fun vars => do
    Term.elabMutualDef vars sc views
    Term.logGoalsAccomplishedSnapshotTask views defsParsedSnap

builtin_initialize
  registerTraceClass `Elab.definition.mkClosure
  registerTraceClass `Elab.definition.header
  registerTraceClass `Elab.definition.value

end Command
end Lean.Elab

/-!
# Note [Delayed-Assigned Metavariables in Free Variable Collection]

Nested declarations using `let rec` should compile correctly even when nested within expressions
that are elaborated using delayed metavariable assignments, such as `match` expressions and tactic
blocks. Previously, declaring a `let rec` within such an expression in the following fashion
```lean
def f x :=
  let rec g :=
    match ... with
    | pat =>
      let rec h := ... g ...
      ... x ...
```
where `g` depends on some free variable bound by `f` (like `x` above) would cause `MutualClosure` to
fail to detect that transitive fvar dependency of `h` (which must pass it as an argument to `g`),
leading to an unbound fvar in the body of `h` that was ultimately fed to the kernel. This occurred
because `MutualClosure` processes let-recs from most to least nested. Initially, the body of `g` is
an application of the delayed-assigned metavariable generated by `match` elaboration; the root
metavariable of that delayed assignment is, in turn, assigned to an expression that refers to the
mvar that will eventually be assigned to `g` once we process that declaration. Therefore, when we
initially process the most-nested declaration `h` (before `g`), we cannot instantiate the
`match`-expression mvar's delayed assignment (since the metavariable that will eventually be
assigned to the yet-unprocessed `g` remains unassigned). Thus, we do not detect any of the fvar
dependencies of `g` in the `match` body -- namely, that corresponding to `x`, which `h` should
therefore also take as a parameter. This also caused a knock-on effect in certain situations,
wherein `h` would compile as an `axiom` rather than as `opaque`, rendering `f` erroneously
noncomputable.
-/
