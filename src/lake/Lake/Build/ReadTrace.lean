/-
Copyright (c) 2026 Cristiano Calcagno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiano Calcagno
-/
module

prelude
public import Lake.Build.Common
import Lean.Compiler.IR.Basic
import Lean.Environment
import Lean.DeclarationRange
import Lean.Compiler.LCNF.Specialize
import Lean.Compiler.LCNF.SpecInfo
import Lean.Meta.Match.MatcherInfo
import Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Meta.Tactic.Grind.Extension
import Lean.Meta.Instances
import Lean.Structure
import Std.Sync.Mutex

namespace Lake
open Lean System

structure ReadEffects where
  image : Array (FilePath × Hash)
  syntaxOnly : Array (String × String)
  isolatedInitializers : Array (String × Hash) := #[]
  deriving FromJson

public structure ToolchainReadEffects where
  hash : Hash
  syntaxOnly : Std.HashMap String String := {}
  isolatedInitializers : Std.HashSet String := {}
  deriving Inhabited

def builtinSyntaxOnly : Array (String × String) := #[
  ("Array._aux_Init_Data_Array_Mem___macroRules_Array_tacticArray_get_dec_1", "Init.Data.Array.Mem"),
  ("Array._aux_Init_Data_Array_Mem___macroRules_Array_tacticArray_mem_dec_1", "Init.Data.Array.Mem"),
  ("Array._aux_Init_Data_Array_Mem___macroRules_tacticDecreasing_trivial_1", "Init.Data.Array.Mem"),
  ("Array._aux_Init_Data_Array_Mem___macroRules_tacticDecreasing_trivial_2", "Init.Data.Array.Mem"),
  ("BitVec.«_aux_Init_Data_BitVec_Basic___macroRules_BitVec_term__#___1»", "Init.Data.BitVec.Basic"),
  ("DerivingHelpers._aux_Init_LawfulBEqTactics___macroRules_DerivingHelpers_tacticDeriving_ReflEq_tactic_1", "Init.LawfulBEqTactics"),
  ("Fin._aux_Init_GetElem___macroRules_tacticGet_elem_tactic_extensible_1", "Init.GetElem"),
  ("Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convRw___1", "Init.Conv"),
  ("Lean.Parser.Tactic._aux_Init_Meta___macroRules_Lean_Parser_Tactic_tacticErw____1", "Init.Meta"),
  ("Lean.Parser.Tactic._aux_Init_TacticsExtra___macroRules_Lean_Parser_Tactic_tacticExact_mod_cast__1", "Init.TacticsExtra"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_rwSeq_1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticAnd_intros_1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticExfalso_1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticHaveI___1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticHave___1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticInfer_instance_1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticLetI___1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticLet___1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticRefine_lift__1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticRfl_1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticRfl_2", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticRfl_3", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticSuffices__1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTrivial_1", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTrivial_2", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTrivial_3", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTrivial_4", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTrivial_5", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTrivial_6", "Init.Tactics"),
  ("Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticTry__1", "Init.Tactics"),
  ("Lean.Parser.Tactic.«_aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticNext_=>__1»", "Init.Tactics"),
  ("Lean.Parser.Tactic.«_aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticNomatch_,,_1»", "Init.Tactics"),
  ("Lean.Parser.Tactic.«_aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tactic_<;>__1»", "Init.Tactics"),
  ("Lean._aux_Init_NotationExtra___macroRules_Lean_solveTactic_1", "Init.NotationExtra"),
  ("Lean._aux_Lean_Exception___macroRules_Lean_termThrowError___1", "Lean.Exception"),
  ("Lean._aux_Lean_Message___macroRules_Lean_termM!__1", "Lean.Message"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___10»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___11»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___1»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___2»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___3»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___4»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___5»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___6»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___7»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___8»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_termSatisfies_binder_pred%___9»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_term∀__,__1»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_BinderPredicates___macroRules_Lean_term∃__,__1»", "Init.BinderPredicates"),
  ("Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1»", "Init.Data.List.Notation"),
  ("Lean.«_aux_Init_NotationExtra___macroRules_Lean_term_Matches_|_1»", "Init.NotationExtra"),
  ("List._aux_Init_Data_List_BasicAux___macroRules_List_tacticSizeOf_list_dec_1", "Init.Data.List.BasicAux"),
  ("List._aux_Init_Data_List_BasicAux___macroRules_tacticDecreasing_trivial_1", "Init.Data.List.BasicAux"),
  ("List.mergeSort._auto_1", "Init.Data.List.Sort.Basic"),
  ("List.nodup_range'._auto_1", "Init.Data.List.Nat.Range"),
  ("List.«_aux_Init_Data_List_Basic___macroRules_List_term_<+:__1»", "Init.Data.List.Basic"),
  ("Std.Legacy.Range.«_aux_Init_Data_Range_Basic___macroRules_Std_Legacy_Range_term[:_]_1»", "Init.Data.Range.Basic"),
  ("Std.Legacy.Range.«_aux_Init_Data_Range_Basic___macroRules_Std_Legacy_Range_term[_:_]_1»", "Init.Data.Range.Basic"),
  ("Std.TreeMap.Raw._auto_1", "Std.Data.TreeMap.Raw.Basic"),
  ("Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_1", "Init.Data.Iterators.Basic"),
  ("Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_2", "Init.Data.Iterators.Basic"),
  ("Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_3", "Init.Data.Iterators.Basic"),
  ("Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_4", "Init.Data.Iterators.Basic"),
  ("Std._aux_Init_Data_Range_Polymorphic_Basic___macroRules_tacticGet_elem_tactic_extensible_1", "Init.Data.Range.Polymorphic.Basic"),
  ("Std.«_aux_Init_Data_Slice_Notation___macroRules_term__[_]_1»", "Init.Data.Slice.Notation"),
  ("String.Legacy.Iterator._aux_Init_Data_String_Iterator___macroRules_tacticDecreasing_trivial_1", "Init.Data.String.Iterator"),
  ("String.Legacy.Iterator._aux_Init_Data_String_Iterator___macroRules_tacticDecreasing_trivial_2", "Init.Data.String.Iterator"),
  ("String._aux_Init_Data_String_Termination___macroRules_tacticDecreasing_trivial_1", "Init.Data.String.Termination"),
  ("String._aux_Init_Data_String_Termination___macroRules_tacticDecreasing_trivial_2", "Init.Data.String.Termination"),
  ("String._aux_Init_Data_String_Termination___macroRules_tacticDecreasing_trivial_3", "Init.Data.String.Termination"),
  ("String._aux_Init_Data_String_Termination___macroRules_tacticDecreasing_trivial_4", "Init.Data.String.Termination"),
  ("_aux_Init_Core___macroRules_Lean_Parser_Tactic_tacticRfl_1", "Init.Core"),
  ("_aux_Init_Data_Range_Basic___macroRules_tacticGet_elem_tactic_extensible_1", "Init.Data.Range.Basic"),
  ("_aux_Init_Data_Range_Polymorphic_GetElemTactic___macroRules_tacticGet_elem_tactic_extensible_1", "Init.Data.Range.Polymorphic.GetElemTactic"),
  ("_aux_Init_Data_ToString_Macro___macroRules_termS!__1", "Init.Data.ToString.Macro"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_1", "Init.LawfulBEqTactics"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_step_1", "Init.LawfulBEqTactics"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_step_2", "Init.LawfulBEqTactics"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_step_3", "Init.LawfulBEqTactics"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_step_4", "Init.LawfulBEqTactics"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_step_5", "Init.LawfulBEqTactics"),
  ("_aux_Init_LawfulBEqTactics___macroRules_tacticDeriving_LawfulEq_tactic_step_6", "Init.LawfulBEqTactics"),
  ("_aux_Init_NotationExtra___macroRules_tacticFunext____1", "Init.NotationExtra"),
  ("_aux_Init_Notation___macroRules_prioDefault_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_prioHigh_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_prioLow_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_stx_?_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_term!__1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_termDepIfThenElse_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_termIfLet_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_termIfThenElse_1", "Init.Notation"),
  ("_aux_Init_Notation___macroRules_termMax_prec_1", "Init.Notation"),
  ("_aux_Init_Tactics___macroRules_tacticGet_elem_tactic_1", "Init.Tactics"),
  ("_aux_Init_Tactics___macroRules_tacticGet_elem_tactic_extensible_1", "Init.Tactics"),
  ("_aux_Init_Tactics___macroRules_tacticGet_elem_tactic_extensible_2", "Init.Tactics"),
  ("_aux_Init_Tactics___macroRules_tacticGet_elem_tactic_extensible_3", "Init.Tactics"),
  ("_aux_Init_WFTactics___macroRules_tacticClean_wf_1", "Init.WFTactics"),
  ("_aux_Init_WFTactics___macroRules_tacticDecreasing_tactic_1", "Init.WFTactics"),
  ("_aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_1", "Init.WFTactics"),
  ("_aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_2", "Init.WFTactics"),
  ("_aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_3", "Init.WFTactics"),
  ("_aux_Init_WFTactics___macroRules_tacticDecreasing_with__1", "Init.WFTactics"),
  ("«_aux_Init_ByCases___macroRules_tacticBy_cases_:__1»", "Init.ByCases"),
  ("«_aux_Init_ByCases___macroRules_tacticBy_cases_:__2»", "Init.ByCases"),
  ("«_aux_Init_Core___macroRules_term_!=__1»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term_!=__2»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term_↔__1»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term_≠__1»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term_≠__2»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term_⊆__1»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term_⊕__1»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term{}_1»", "Init.Core"),
  ("«_aux_Init_Core___macroRules_term∅_1»", "Init.Core"),
  ("«_aux_Init_Data_Array_Basic___macroRules_term#[_,]_1»", "Init.Data.Array.Basic"),
  ("«_aux_Init_GetElem___macroRules_term__[_]'__1»", "Init.GetElem"),
  ("«_aux_Init_GetElem___macroRules_term__[_]_!_1»", "Init.GetElem"),
  ("«_aux_Init_GetElem___macroRules_term__[_]_1»", "Init.GetElem"),
  ("«_aux_Init_GetElem___macroRules_term__[_]_?_1»", "Init.GetElem"),
  ("«_aux_Init_NotationExtra___macroRules_term_×__1_1»", "Init.NotationExtra"),
  ("«_aux_Init_NotationExtra___macroRules_term{_}_1»", "Init.NotationExtra"),
  ("«_aux_Init_NotationExtra___macroRules_termΣ'_,__1»", "Init.NotationExtra"),
  ("«_aux_Init_NotationExtra___macroRules_term∃_,__1»", "Init.NotationExtra"),
  ("«_aux_Init_Notation___macroRules_stx_,*_1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_stx_,+_1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term-__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term-__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_%__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_%__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_&&&__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_&&&__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_&&__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_*>__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_*__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_*__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_++__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_++__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_+__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_+__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_-__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_-__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_/__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_/__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_::__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<$>__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<*__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<<<__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<|>__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_<|__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_==__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_==__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_=__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_=__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_>>=__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_>>>__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_>__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_>__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_^^^__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_^^^__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_^__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_^__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_|>__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_||__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_|||__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_|||__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_×__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_∈__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_∉__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_∘__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_∧__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_∨__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_≍__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_≤__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_≤__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_≥__1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term_≥__2»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term{_:_//_}_1»", "Init.Notation"),
  ("«_aux_Init_Notation___macroRules_term¬__1»", "Init.Notation"),
  ("«_aux_Init_Tactics___macroRules_term‹_›_1»", "Init.Tactics")
]

initialize effectsCache : Std.Mutex (Option (FilePath × ToolchainReadEffects)) ← Std.Mutex.new none

/-- Syntax-only summaries belong to the toolchain whose native code was audited. -/
public def toolchainReadEffects (install : LeanInstall) : IO ToolchainReadEffects :=
  effectsCache.atomically do
    if let some (root, effects) ← get then
      if root == install.sysroot then return effects
    let image := #[install.lean] ++ install.sharedDynlibs.map (·.path)
    let mut hashes := #[]
    let mut hash := Hash.nil
    for path in image.qsort (·.toString < ·.toString) do
      let h ← computeFileHash path
      hashes := hashes.push (path, h)
      hash := hash.mix h
    let mut effects : ToolchainReadEffects := {
      hash := hash.mix (.ofString "builtinSyntaxOnlyV1")
      syntaxOnly := .ofList builtinSyntaxOnly.toList
    }
    let path := install.sysroot / "share" / "lean" / "read-effects.json"
    if let .ok text ← IO.FS.readFile path |>.toBaseIO then
      if let .ok summary := Json.parse text >>= fromJson? (α := ReadEffects) then
        if summary.image.size == hashes.size && hashes.all (fun (path, h) =>
            summary.image.any (fun (p, v) => install.sysroot / p == path && v == h)) then
          effects := {
            hash := hash.mix (.ofText text)
            syntaxOnly := .ofList summary.syntaxOnly.toList
            isolatedInitializers := .ofList (summary.isolatedInitializers.toList.map (·.1))
          }
    set (some (install.sysroot, effects))
    return effects

/-- The input hash includes the interpreter and source options used for the recording. -/
public structure ModuleReadTrace where
  ownInputs : Hash
  reads : Hash
  /-- Set only when a kept build actually has duplicate declaration names across imports. -/
  recheckConflicts : Bool := false
  /-- For each local transitive import: `(name, fullHash, oleanHash, privHash, irHash)`. -/
  imports : Array (Name × Hash × Hash × Hash × Hash)
  deriving FromJson, ToJson

def localState (ext : String) : Bool :=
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
   "Lean.Compiler.inlineAttrs",
   "Lean.Meta.completionBlackListExt",
   "Lean.Elab.Term.elabAsElim",
   "Lean.Meta.simpExtension",
   "Lean.Meta.simpExtension.moduleSummary",
   "Lean.Meta.instanceExtension",
   "Lean.Meta.instanceExtension.moduleSummary",
   "recExt",
   "Lean.Meta.structuralRecArgPosExt",
   "Lean.Compiler.LCNF.specExtension",
   "Lean.Meta.congrKindsExt",
   "Lean.protectedExt",
   "Lean.Compiler.nospecializeAttr",
   "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
   "Lean.projectionFnInfoExt",
   "Lean.noConfusionExt",
   "Lean.Compiler.LCNF.monoTypeExt",
   "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
   "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
   "_private.Lean.Structure.0.Lean.structureExt",
   "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
   "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt"].contains ext

def discrKeyHeadName : Meta.DiscrTree.Key → Name
  | .const n _  => n
  | .fvar ..    => `_discr_fvar
  | .lit ..     => `_discr_lit
  | .star       => `_discr_star
  | .other      => `_discr_other
  | .arrow      => `_discr_arrow
  | .proj s _ _ => s

def simpWrapperInfo? : Meta.DiscrTree.Key → Option (Nat × String)
  | .const `Eq 3            => some (1, "Lean.Meta.simpExtension.Eq")
  | .const `HEq 4           => some (1, "Lean.Meta.simpExtension.HEq")
  | .const `SizeOf.sizeOf 3 => some (0, "Lean.Meta.simpExtension.SizeOf")
  | .const `BEq.beq 4       => some (0, "Lean.Meta.simpExtension.BEq")
  | .const `Iff 2           => some (0, "Lean.Meta.simpExtension.Iff")
  | .const `Not 1           => some (0, "Lean.Meta.simpExtension.Not")
  | _                       => none

def skipDiscrSubtrees (keys : Array Meta.DiscrTree.Key) (idx count : Nat) : Option Nat := Id.run do
  let mut i := idx
  let mut rem := count
  while rem > 0 do
    if h : i < keys.size then
      rem := rem - 1 + keys[i].arity
      i := i + 1
    else
      return none
  return some i

def specializationExt := "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt"
def axiomExt := "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"

def reviewedExtension (ext : String) : Bool :=
  localState ext || ext == specializationExt || ext == axiomExt ||
  ["Lean.Meta.simpExtension", "Lean.Meta.simpExtension.moduleSummary", "Lean.Meta.instanceExtension",
   "Lean.Meta.instanceExtension.moduleSummary", "_private.Lean.Namespace.0.Lean.namespacesExt",
   "Lean.Meta.Grind.grindExt", "_private.Lean.ExtraModUses.0.Lean.extraModUses"].contains ext

@[extern "lean_hash_compacted_value"]
unsafe opaque compactHash {α : Type} (v : @& α) : IO UInt64

def signature : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo {v with value := .bvar 0}
  | .opaqueInfo v => .opaqueInfo {v with value := .bvar 0}
  | .thmInfo v => .thmInfo {v with value := .bvar 0}
  | c => c

def isTheoremInfo : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

unsafe def entryKey? (ext : String) (e : EnvExtensionEntry) : Option Name := Id.run do
  if ext == "Lean.IR.declMapExt" then return some (unsafeCast e : IR.Decl).name
  if ext == "Lean.Compiler.LCNF.impureSigExt" then return some (unsafeCast e : Compiler.LCNF.Signature .impure).name
  if ext == "Lean.Compiler.LCNF.baseExt" || ext == "Lean.Compiler.LCNF.monoExt" then
    return some (unsafeCast e : Compiler.LCNF.Decl .pure).name
  if ext == specializationExt then
    return some (.num .anonymous (unsafeCast e : Compiler.LCNF.Specialize.CacheEntry).key.hash.toNat)
  if ext == "Lean.Compiler.LCNF.specExtension" then
    return some (unsafeCast e : Compiler.LCNF.SpecEntry).declName
  if ext == "_private.Lean.Structure.0.Lean.structureExt" then
    return some (unsafeCast e : StructureInfo).structName
  if ext == "Lean.Meta.Match.Extension.extension" then
    return some (unsafeCast e : Meta.Match.Extension.Entry).name
  if ext == "Lean.defeqAttr" || ext == "Lean.backwardDefeqAttr" || ext == "Lean.auxRecExt" ||
      ext == "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt" ||
      ext == "Lean.Meta.completionBlackListExt" || ext == "Lean.Elab.Term.elabAsElim" ||
      ext == "recExt" || ext == "Lean.protectedExt" || ext == "Lean.Compiler.nospecializeAttr" ||
      ext == "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt" ||
      ext == "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt" ||
      ext == "_private.Lean.Namespace.0.Lean.namespacesExt" then
    return some (unsafeCast e : Name)
  if ext == "Lean.declRangeExt" || ext == "Lean.docStringExt" || ext == "Lean.versoDocStringExt" ||
      ext == "_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt" || ext == axiomExt ||
      ext == "Lean.Compiler.implementedByAttr" || ext == "reducibilityCore" ||
      ext == "Lean.Elab.WF.eqnInfoExt" || ext == "Lean.Elab.Structural.eqnInfoExt" ||
      ext == "Lean.Elab.PartialFixpoint.eqnInfoExt" ||
      ext == "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt" ||
      ext == "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt" ||
      ext == "Lean.Compiler.inlineAttrs" ||
      ext == "Lean.Meta.structuralRecArgPosExt" || ext == "Lean.Meta.congrKindsExt" ||
      ext == "Lean.projectionFnInfoExt" || ext == "Lean.noConfusionExt" ||
      ext == "Lean.Compiler.LCNF.monoTypeExt" ||
      ext == "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt" ||
      ext == "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt" ||
      ext == "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt" ||
      ext == "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt" ||
      ext == "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr" ||
      ext == "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt" then
    return some (unsafeCast e : Name × EnvExtensionEntry).1
  return none

/-- Pre-hashed per-module index, serialized to `.lake/build/readidx/<oleanHash>.idx`.
All stored values are heap-owned (no references into any `CompactedRegion`). -/
structure CachedModule where
  importsHash : UInt64
  constNamesHash : UInt64
  unreviewedExtHash : UInt64
  /-- `(fullNameStr, suffixStr)` for each exported constant name. -/
  constNames : Array (String × String)
  /-- Each constant: `nameStr → (isThm, sigHash, bodyHash)`. -/
  constEntries : Std.HashMap String (Bool × UInt64 × UInt64)
  extraConstNames : Array String
  /-- Reviewed extensions present in this module: `extName → (wholeHash, keyHashes)`. -/
  reviewedExts : Std.HashMap String (UInt64 × Std.HashMap String UInt64)
  deriving Inhabited

/-! Compact binary codec for `CachedModule`. -/
namespace IdxCodec

def magic : UInt32 := 0x4C524936 -- "LRI6"

@[inline] def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  let b := b.push (v &&& 0xff).toUInt8
  let b := b.push ((v >>> 8) &&& 0xff).toUInt8
  let b := b.push ((v >>> 16) &&& 0xff).toUInt8
  b.push ((v >>> 24) &&& 0xff).toUInt8

@[inline] def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  let b := pushU32 b (v &&& 0xffffffff).toUInt32
  pushU32 b (v >>> 32).toUInt32

@[inline] def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  (pushU32 b bytes.size.toUInt32).append bytes

def encode (m : CachedModule) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 4096
  b := pushU32 b magic
  b := pushU64 b m.importsHash
  b := pushU64 b m.constNamesHash
  b := pushU64 b m.unreviewedExtHash
  b := pushU32 b m.constNames.size.toUInt32
  for (full, suf) in m.constNames do
    b := pushStr b full
    b := pushStr b suf
  b := pushU32 b m.constEntries.size.toUInt32
  for (k, (isThm, sigH, bodyH)) in m.constEntries do
    b := pushStr b k
    b := b.push (if isThm then 1 else 0)
    b := pushU64 b sigH
    b := pushU64 b bodyH
  b := pushU32 b m.extraConstNames.size.toUInt32
  for s in m.extraConstNames do
    b := pushStr b s
  b := pushU32 b m.reviewedExts.size.toUInt32
  for (ext, (wholeH, kmap)) in m.reviewedExts do
    b := pushStr b ext
    b := pushU64 b wholeH
    b := pushU32 b kmap.size.toUInt32
    for (k, kh) in kmap do
      b := pushStr b k
      b := pushU64 b kh
  return b

structure Reader where
  data : ByteArray
  pos : Nat

@[inline] def readU8 (r : Reader) : Option (UInt8 × Reader) :=
  if h : r.pos < r.data.size then
    some (r.data[r.pos], {r with pos := r.pos + 1})
  else none

@[inline] def readU32 (r : Reader) : Option (UInt32 × Reader) :=
  if r.pos + 4 ≤ r.data.size then
    let b0 := r.data[r.pos]!.toUInt32
    let b1 := r.data[r.pos + 1]!.toUInt32
    let b2 := r.data[r.pos + 2]!.toUInt32
    let b3 := r.data[r.pos + 3]!.toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), {r with pos := r.pos + 4})
  else none

@[inline] def readU64 (r : Reader) : Option (UInt64 × Reader) := do
  let (lo, r) ← readU32 r
  let (hi, r) ← readU32 r
  return (lo.toUInt64 ||| (hi.toUInt64 <<< 32), r)

@[inline] def readStr (r : Reader) : Option (String × Reader) := do
  let (len, r) ← readU32 r
  let n := len.toNat
  if r.pos + n ≤ r.data.size then
    let slice := r.data.extract r.pos (r.pos + n)
    match String.fromUTF8? slice with
    | some s => some (s, {r with pos := r.pos + n})
    | none => none
  else none

def decode (data : ByteArray) : Option CachedModule := do
  let mut r : Reader := {data, pos := 0}
  let (mg, r') ← readU32 r
  if mg != magic then none
  r := r'
  let (importsHash, r') ← readU64 r; r := r'
  let (constNamesHash, r') ← readU64 r; r := r'
  let (unreviewedExtHash, r') ← readU64 r; r := r'
  let (cnLen, r') ← readU32 r; r := r'
  let mut constNames := Array.emptyWithCapacity cnLen.toNat
  for _ in [:cnLen.toNat] do
    let (full, r1) ← readStr r
    let (suf, r2) ← readStr r1
    r := r2
    constNames := constNames.push (full, suf)
  let (ceLen, r') ← readU32 r; r := r'
  let mut constEntries : Std.HashMap String (Bool × UInt64 × UInt64) :=
    Std.HashMap.emptyWithCapacity ceLen.toNat
  for _ in [:ceLen.toNat] do
    let (k, r1) ← readStr r
    let (tb, r2) ← readU8 r1
    let (sigH, r3) ← readU64 r2
    let (bodyH, r4) ← readU64 r3
    r := r4
    constEntries := constEntries.insert k (tb != 0, sigH, bodyH)
  let (exLen, r') ← readU32 r; r := r'
  let mut extraConstNames := Array.emptyWithCapacity exLen.toNat
  for _ in [:exLen.toNat] do
    let (s, r1) ← readStr r; r := r1
    extraConstNames := extraConstNames.push s
  let (reLen, r') ← readU32 r; r := r'
  let mut reviewedExts : Std.HashMap String (UInt64 × Std.HashMap String UInt64) :=
    Std.HashMap.emptyWithCapacity reLen.toNat
  for _ in [:reLen.toNat] do
    let (ext, r1) ← readStr r
    let (wholeH, r2) ← readU64 r1
    let (kmLen, r3) ← readU32 r2
    r := r3
    let mut kmap : Std.HashMap String UInt64 := Std.HashMap.emptyWithCapacity kmLen.toNat
    for _ in [:kmLen.toNat] do
      let (k, r4) ← readStr r
      let (kh, r5) ← readU64 r4
      r := r5
      kmap := kmap.insert k kh
    reviewedExts := reviewedExts.insert ext (wholeH, kmap)
  return {
    importsHash, constNamesHash, unreviewedExtHash
    constNames, constEntries, extraConstNames, reviewedExts
  }

end IdxCodec

/-- Pre-computed diff between two versions of an imported module's `.olean` index. -/
structure ModuleDiff where
  importsChanged : Bool := false
  unreviewedExtChanged : Bool := false
  declsChanged : Bool := false
  anyNameChanged : Bool := false
  addedNames : Std.HashSet String := {}
  sigChanged : Std.HashSet String := {}
  infoChanged : Std.HashSet String := {}
  bodyChanged : Std.HashSet String := {}
  changedSuffixes : Std.HashSet String := {}
  extWholeChanged : Std.HashSet String := {}
  extKeysChanged : Std.HashSet (String × String) := {}
  deriving Inhabited

initialize idxCache : Std.Mutex (Std.HashMap Hash CachedModule) ← Std.Mutex.new {}
initialize constNameSetCache : Std.Mutex (Std.HashMap Hash (Std.HashSet String)) ← Std.Mutex.new {}
initialize diffCache : Std.Mutex (Std.HashMap (Hash × Hash) ModuleDiff) ← Std.Mutex.new {}

unsafe def indexModuleData (data : Lean.ModuleData) : IO CachedModule := do
  let importsHash ← compactHash data.imports
  let mut constNames := Array.emptyWithCapacity data.constNames.size
  let mut constNamesHash : UInt64 := 0x517cc1b727220a95
  for n in data.constNames do
    let full ← Runtime.deepCopy n.toString
    let suf ← Runtime.deepCopy (n.updatePrefix .anonymous).toString
    constNamesHash := mixHash constNamesHash (hash full)
    constNames := constNames.push (full, suf)
  let mut constEntries : Std.HashMap String (Bool × UInt64 × UInt64) :=
    Std.HashMap.emptyWithCapacity data.constants.size
  for c in data.constants do
    let nameStr ← Runtime.deepCopy c.name.toString
    let isThm := isTheoremInfo c
    let sigH ← compactHash (signature c)
    let bodyH ← match c with
      | .defnInfo _ | .opaqueInfo _ | .thmInfo _ => compactHash c
      | _ => pure sigH
    constEntries := constEntries.insert nameStr (isThm, sigH, bodyH)
  let mut extraConstNames := Array.emptyWithCapacity data.extraConstNames.size
  for n in data.extraConstNames do
    extraConstNames := extraConstNames.push (← Runtime.deepCopy n.toString)
  let mut unreviewedExtHash : UInt64 := 0x123456789abcdef0
  let mut reviewedExts : Std.HashMap String (UInt64 × Std.HashMap String UInt64) := {}
  for (name, es) in data.entries do
    let ext ← Runtime.deepCopy name.toString
    if !reviewedExtension ext then
      let extH ← compactHash es
      unreviewedExtHash := mixHash unreviewedExtHash (mixHash (hash ext) extH)
    else
      let wholeH ← compactHash es
      let mut keyHashes : Std.HashMap String UInt64 := {}
      let addKeyHash (khMap : Std.HashMap String UInt64) (k : String) (eh : UInt64) :=
        khMap.alter k fun prev => some (mixHash (prev.getD 0x9e3779b97f4a7c15) eh)
      if ext == "Lean.Meta.simpExtension" then
        let mut subExts : Std.HashMap String (UInt64 × Std.HashMap String UInt64) := {}
        let addSubKey (m : Std.HashMap String (UInt64 × Std.HashMap String UInt64))
            (subExt k : String) (eh : UInt64) :=
          m.alter subExt fun prev =>
            let (wh, km) := prev.getD (0x9e3779b97f4a7c15, {})
            let km := addKeyHash (addKeyHash km k eh) "_discr_any" eh
            some (mixHash wh eh, km)
        for e in es do
          let eh ← compactHash e
          let entry : Meta.SimpEntry := match (unsafeCast e : ScopedEnvExtension.Entry Meta.SimpEntry) with
            | .global x => x
            | .scoped _ x => x
          match entry with
          | .thm t =>
            let k0 := t.keys[0]?.getD .star
            let mut bucketedInSub := false
            if t.post then
              if let some (pos, subExt) := simpWrapperInfo? k0 then
                match (skipDiscrSubtrees t.keys 1 pos).bind (t.keys[·]?) with
                | some (.const c _) | some (.proj c _ _) =>
                  let ck ← Runtime.deepCopy c.toString
                  subExts := addSubKey subExts subExt ck eh
                  bucketedInSub := true
                | _ => pure ()
            if !bucketedInSub then
              let hk := discrKeyHeadName k0
              let k ← Runtime.deepCopy hk.toString
              keyHashes := addKeyHash keyHashes k eh
            match t.origin with
            | .decl n _ inv =>
              let nk ← Runtime.deepCopy n.toString
              keyHashes := addKeyHash keyHashes nk eh
              if inv then
                keyHashes := addKeyHash keyHashes "_discr_star" eh
            | _ => pure ()
          | .toUnfold n | .toUnfoldThms n _ =>
            let nk ← Runtime.deepCopy n.toString
            keyHashes := addKeyHash keyHashes nk eh
        for (subExt, pair) in subExts do
          reviewedExts := reviewedExts.insert subExt pair
      else if ext == "Lean.Meta.Grind.grindExt" then
        for e in es do
          match (unsafeCast e : ScopedEnvExtension.Entry Meta.Grind.Entry) with
          | .scoped ns _ =>
            let nk ← Runtime.deepCopy ns.toString
            let eh ← compactHash e
            keyHashes := addKeyHash keyHashes nk eh
          | .global _ => pure ()
      else if ext == "Lean.Meta.instanceExtension" then
        for e in es do
          let eh ← compactHash e
          let entry : Meta.InstanceEntry := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with
            | .global x => x
            | .scoped _ x => x
          let hk := discrKeyHeadName (entry.keys[0]?.getD .star)
          let k ← Runtime.deepCopy hk.toString
          keyHashes := addKeyHash keyHashes k eh
          if let some n := entry.globalName? then
            let nk ← Runtime.deepCopy n.toString
            keyHashes := addKeyHash keyHashes nk eh
      else
        for e in es do
          match entryKey? ext e with
          | some n =>
            let k ← Runtime.deepCopy n.toString
            let eh ← compactHash e
            keyHashes := addKeyHash keyHashes k eh
          | none => pure ()
      reviewedExts := reviewedExts.insert ext (wholeH, keyHashes)
  return {
    importsHash, constNamesHash, unreviewedExtHash
    constNames, constEntries, extraConstNames, reviewedExts
  }

@[noinline]
unsafe def loadCachedModuleCore (file : FilePath) : IO (CompactedRegion × CachedModule) := do
  let (data, region) ← readModuleData file
  let m ← indexModuleData data
  return (region, m)

@[noinline]
unsafe def loadCachedIRCore (irSigPath irPath : FilePath) : IO (Array CompactedRegion × Option CachedModule) := do
  let parts ← readModuleDataParts #[irSigPath, irPath]
  let regions := parts.map (·.2)
  match parts[1]? with
  | some (data, _) =>
    let m ← indexModuleData data
    return (regions, some m)
  | none => return (regions, none)

@[noinline]
unsafe def loadCachedPrivCore (oleanPath serverPath privPath : FilePath) :
    IO (Array CompactedRegion × Option CachedModule) := do
  let parts ← readModuleDataParts #[oleanPath, serverPath, privPath]
  let regions := parts.map (·.2)
  match parts[2]? with
  | some (data, _) =>
    let m ← indexModuleData data
    return (regions, some m)
  | none => return (regions, none)

def idxFilePath (idxDir : FilePath) (oleanHash : Hash) : FilePath :=
  idxDir / s!"{oleanHash}.idx"

def writeIdxFile (idxDir : FilePath) (oleanHash : Hash) (m : CachedModule) : IO Unit := do
  let dst := idxFilePath idxDir oleanHash
  if ← dst.pathExists then return
  IO.FS.createDirAll idxDir
  let tmp := idxDir / s!"{oleanHash}.{← IO.monoNanosNow}.tmp"
  IO.FS.writeBinFile tmp (IdxCodec.encode m)
  try
    IO.FS.rename tmp dst
  catch _ =>
    try IO.FS.removeFile tmp catch _ => pure ()

def mkConstNameSet (cns : Array (String × String)) : Std.HashSet String :=
  cns.foldl (init := Std.HashSet.emptyWithCapacity cns.size) fun s (full, _) => s.insert full

def readIdxFile? (idxDir : FilePath) (oleanHash : Hash) : IO (Option CachedModule) := do
  if let some m ← idxCache.atomically (return (← get)[oleanHash]?) then
    return some m
  let p := idxFilePath idxDir oleanHash
  unless ← p.pathExists do return none
  let bytes ← IO.FS.readBinFile p
  let some m := IdxCodec.decode bytes | return none
  idxCache.atomically (modify (·.insert oleanHash m))
  constNameSetCache.atomically (modify (·.insert oleanHash (mkConstNameSet m.constNames)))
  return some m

unsafe def getOrBuildModuleIdx (idxDir : FilePath) (oleanPath : FilePath) (oleanHash : Hash) : IO CachedModule := do
  if let some m ← readIdxFile? idxDir oleanHash then
    return m
  let (region, m) ← loadCachedModuleCore oleanPath
  region.free
  writeIdxFile idxDir oleanHash m
  idxCache.atomically (modify (·.insert oleanHash m))
  constNameSetCache.atomically (modify (·.insert oleanHash (mkConstNameSet m.constNames)))
  return m

@[noinline]
unsafe def loadConstNameSetCore (file : FilePath) : IO (CompactedRegion × Std.HashSet String) := do
  let (data, region) ← readModuleData file
  let mut out := Std.HashSet.emptyWithCapacity data.constNames.size
  for n in data.constNames do
    out := out.insert (← Runtime.deepCopy n.toString)
  return (region, out)

unsafe def getCachedConstNameSet (idxDir : FilePath) (file : Option FilePath) (idxHash : Hash) : IO (Option (Std.HashSet String)) := do
  if let some names ← constNameSetCache.atomically (return (← get)[idxHash]?) then
    return some names
  if let some m ← readIdxFile? idxDir idxHash then
    return some (mkConstNameSet m.constNames)
  let some f := file | return none
  let (region, names) ← loadConstNameSetCore f
  region.free
  constNameSetCache.atomically (modify (·.insert idxHash names))
  return some names

/-- Fast O(|touched| * |imports|) check whether any newly added or modified non-private declaration
name appears in two distinct transitive imports (or may collide with stdlib). -/
unsafe def hasTouchedImportNameConflict (idxDir : FilePath)
    (paths : Array (Option FilePath × Hash))
    (touched : Array String) (added : Std.HashSet String) : IO Bool := do
  if touched.isEmpty then return false
  for n in added do
    if !n.startsWith "_private." then
      if n.startsWith "Init." || n.startsWith "Std." ||
          n.startsWith "Lean." || n.startsWith "Lake." then
        return true
  -- Batch-lookup cached name sets under a single mutex acquisition.
  let cached ← constNameSetCache.atomically do
    let m ← get
    return paths.map fun (_, h) => m[h]?
  let mut seenOnce : Std.HashSet String := {}
  for i in [:paths.size] do
    let nameSet ← match cached[i]! with
      | some s => pure s
      | none =>
        let (file?, h) := paths[i]!
        match ← getCachedConstNameSet idxDir file? h with
        | some s => pure s
        | none => return true
    for n in touched do
      if nameSet.contains n then
        if seenOnce.contains n then
          return true
        seenOnce := seenOnce.insert n
  return false

def diffCachedModules (old new : CachedModule) : ModuleDiff := Id.run do
  let importsChanged := old.importsHash != new.importsHash
  let unreviewedExtChanged := old.unreviewedExtHash != new.unreviewedExtHash
  if importsChanged || unreviewedExtChanged then
    return { importsChanged, unreviewedExtChanged }
  let declsChanged := old.constNamesHash != new.constNamesHash
  let mut sigChanged : Std.HashSet String := {}
  let mut infoChanged : Std.HashSet String := {}
  let mut bodyChanged : Std.HashSet String := {}
  for (k, (oldThm, oldSig, oldBody)) in old.constEntries do
    match new.constEntries[k]? with
    | none => sigChanged := sigChanged.insert k
    | some (newThm, newSig, newBody) =>
      if oldThm != newThm || oldSig != newSig then
        sigChanged := sigChanged.insert k
      else if oldBody != newBody then
        if !oldThm then infoChanged := infoChanged.insert k
        else bodyChanged := bodyChanged.insert k
  for (k, _) in new.constEntries do
    if !old.constEntries.contains k then
      sigChanged := sigChanged.insert k
  let mut anyNameChanged := false
  let mut addedNames : Std.HashSet String := {}
  let mut changedSuffixes : Std.HashSet String := {}
  if declsChanged then
    let oldSet : Std.HashSet String := old.constNames.foldl (init := {}) fun s (f, _) => s.insert f
    let newSet : Std.HashSet String := new.constNames.foldl (init := {}) fun s (f, _) => s.insert f
    for (f, suf) in old.constNames do
      if !newSet.contains f then
        anyNameChanged := true
        changedSuffixes := changedSuffixes.insert suf
    for (f, suf) in new.constNames do
      if !oldSet.contains f then
        anyNameChanged := true
        addedNames := addedNames.insert f
        changedSuffixes := changedSuffixes.insert suf
  let oldExtra : Std.HashSet String := old.extraConstNames.foldl (init := {}) (·.insert ·)
  let newExtra : Std.HashSet String := new.extraConstNames.foldl (init := {}) (·.insert ·)
  for s in old.extraConstNames do
    if !newExtra.contains s then sigChanged := sigChanged.insert s
  for s in new.extraConstNames do
    if !oldExtra.contains s then sigChanged := sigChanged.insert s
  let mut extWholeChanged : Std.HashSet String := {}
  let mut extKeysChanged : Std.HashSet (String × String) := {}
  for (ext, (oldWhole, oldKeys)) in old.reviewedExts do
    match new.reviewedExts[ext]? with
    | none =>
      extWholeChanged := extWholeChanged.insert ext
      for (k, _) in oldKeys do
        extKeysChanged := extKeysChanged.insert (ext, k)
    | some (newWhole, newKeys) =>
      if oldWhole != newWhole then
        extWholeChanged := extWholeChanged.insert ext
        for (k, kh) in oldKeys do
          if newKeys[k]? != some kh then
            extKeysChanged := extKeysChanged.insert (ext, k)
        for (k, _) in newKeys do
          if !oldKeys.contains k then
            extKeysChanged := extKeysChanged.insert (ext, k)
  for (ext, (_, newKeys)) in new.reviewedExts do
    if !old.reviewedExts.contains ext then
      extWholeChanged := extWholeChanged.insert ext
      for (k, _) in newKeys do
        extKeysChanged := extKeysChanged.insert (ext, k)
  return {
    importsChanged := false, unreviewedExtChanged := false, declsChanged, anyNameChanged
    addedNames, sigChanged, infoChanged, bodyChanged, changedSuffixes, extWholeChanged, extKeysChanged
  }

unsafe def getOrBuildIRIdx (idxDir : FilePath) (irSigPath irPath : FilePath) (irHash : Hash) :
    IO (Option CachedModule) := do
  if let some m ← readIdxFile? idxDir irHash then
    return some m
  let (regions, m?) ← loadCachedIRCore irSigPath irPath
  for r in regions.reverse do
    r.free
  let some m := m? | return none
  writeIdxFile idxDir irHash m
  idxCache.atomically (modify (·.insert irHash m))
  return some m

unsafe def getOrBuildPrivIdx (idxDir : FilePath) (oleanPath serverPath privPath : FilePath)
    (privHash : Hash) : IO (Option CachedModule) := do
  if let some m ← readIdxFile? idxDir privHash then
    return some m
  let (regions, m?) ← loadCachedPrivCore oleanPath serverPath privPath
  for r in regions.reverse do
    r.free
  let some m := m? | return none
  writeIdxFile idxDir privHash m
  idxCache.atomically (modify (·.insert privHash m))
  return some m

unsafe def getCachedDiff (idxDir : FilePath) (oldHash newHash : Hash) (newOleanPath : FilePath) :
    IO (Option ModuleDiff) := do
  if let some d ← diffCache.atomically (return (← get)[(oldHash, newHash)]?) then
    return some d
  let some oldMod ← readIdxFile? idxDir oldHash | return none
  let newMod ← getOrBuildModuleIdx idxDir newOleanPath newHash
  let d := diffCachedModules oldMod newMod
  diffCache.atomically (modify (·.insert (oldHash, newHash) d))
  return some d

unsafe def getCachedIRDiff (idxDir : FilePath) (oldIrHash newIrHash : Hash)
    (irSigPath irPath : FilePath) : IO (Option ModuleDiff) := do
  if let some d ← diffCache.atomically (return (← get)[(oldIrHash, newIrHash)]?) then
    return some d
  let some oldMod ← readIdxFile? idxDir oldIrHash | return none
  let some newMod ← getOrBuildIRIdx idxDir irSigPath irPath newIrHash | return none
  let d := diffCachedModules oldMod newMod
  diffCache.atomically (modify (·.insert (oldIrHash, newIrHash) d))
  return some d

unsafe def getCachedPrivDiff (idxDir : FilePath) (oldPrivHash newPrivHash : Hash)
    (oleanPath serverPath privPath : FilePath) : IO (Option ModuleDiff) := do
  if let some d ← diffCache.atomically (return (← get)[(oldPrivHash, newPrivHash)]?) then
    return some d
  let some oldMod ← readIdxFile? idxDir oldPrivHash | return none
  let some newMod ← getOrBuildPrivIdx idxDir oleanPath serverPath privPath newPrivHash | return none
  let d := diffCachedModules oldMod newMod
  diffCache.atomically (modify (·.insert (oldPrivHash, newPrivHash) d))
  return some d

structure ImportHashInfo where
  oleanPath : FilePath
  fullHash : Hash
  oleanHash : Hash
  privHash : Hash
  irHash : Hash
  privPaths? : Option (FilePath × FilePath × FilePath)
  irPaths? : Option (FilePath × FilePath)

def computeImportHashes (arts : ImportArtifacts) (isModule isImportAll needsMeta : Bool) :
    JobM (Option ImportHashInfo) := do
  let some path := arts.olean? | return none
  let oleanH ← fetchFileHash path
  if !isModule then
    unless arts.toArrays == #[#[path]] do return none
    return some { oleanPath := path, fullHash := oleanH, oleanHash := oleanH, privHash := Hash.nil, irHash := Hash.nil, privPaths? := none, irPaths? := none }
  else if isImportAll then
    let some sPath := arts.oleanServer? | return none
    let some pPath := arts.oleanPrivate? | return none
    let some irSigPath := arts.irSig? | return none
    let some irPath := arts.ir? | return none
    let privH := oleanH.mix (← fetchFileHash sPath) |>.mix (← fetchFileHash pPath)
    let irH := (← fetchFileHash irSigPath).mix (← fetchFileHash irPath)
    let full := privH.mix irH
    return some { oleanPath := path, fullHash := full, oleanHash := oleanH, privHash := privH, irHash := irH, privPaths? := some (path, sPath, pPath), irPaths? := some (irSigPath, irPath) }
  else if needsMeta then
    let some irSigPath := arts.irSig? | return none
    let some irPath := arts.ir? | return none
    let irH := (← fetchFileHash irSigPath).mix (← fetchFileHash irPath)
    let full := oleanH.mix irH
    return some { oleanPath := path, fullHash := full, oleanHash := oleanH, privHash := Hash.nil, irHash := irH, privPaths? := none, irPaths? := some (irSigPath, irPath) }
  else
    return some { oleanPath := path, fullHash := oleanH, oleanHash := oleanH, privHash := Hash.nil, irHash := Hash.nil, privPaths? := none, irPaths? := none }

/-- Record the initial read trace after building a module.
Does NOT parse `.olean.reads` or run per-import projections — only saves this module's `.idx`. -/
public def recordModuleReadTrace? (idxDir : FilePath) (ownInputs : Hash)
    (selfOlean : FilePath) (selfOleanHash : Hash) (readsFile : FilePath)
    (imports : NameMap ImportArtifacts)
    (isModule : Bool := false) (metaImports : NameSet := {}) : JobM (Option ModuleReadTrace) := do
  try
    go
  catch e =>
    dropLogFrom e
    return none
where
  go : JobM (Option ModuleReadTrace) := do
    -- Always save this module's `.idx` so downstream incremental checks can diff against it.
    let _ ← unsafe getOrBuildModuleIdx idxDir selfOlean selfOleanHash
    unless ← readsFile.pathExists do return none
    let reads ← computeFileHash readsFile
    let inputs := imports.toArray
    if inputs.isEmpty then return none
    let mut answers := Array.emptyWithCapacity inputs.size
    let mut pendingPriv : Array (FilePath × FilePath × FilePath × Hash) := #[]
    let mut pendingIR : Array (FilePath × FilePath × Hash) := #[]
    for (n, arts) in inputs do
      let isImportAll := isModule && arts.oleanPrivate?.isSome
      let needsMeta := isModule && metaImports.contains n
      let some info ← computeImportHashes arts isModule isImportAll needsMeta
        | return none
      unless ← (idxFilePath idxDir info.oleanHash).pathExists do
        let _ ← unsafe getOrBuildModuleIdx idxDir info.oleanPath info.oleanHash
      if isImportAll then
        if let some (oPath, sPath, pPath) := info.privPaths? then
          unless ← (idxFilePath idxDir info.privHash).pathExists do
            pendingPriv := pendingPriv.push (oPath, sPath, pPath, info.privHash)
        if let some (irSigPath, irPath) := info.irPaths? then
          unless ← (idxFilePath idxDir info.irHash).pathExists do
            pendingIR := pendingIR.push (irSigPath, irPath, info.irHash)
      else if needsMeta then
        if let some (irSigPath, irPath) := info.irPaths? then
          unless ← (idxFilePath idxDir info.irHash).pathExists do
            pendingIR := pendingIR.push (irSigPath, irPath, info.irHash)
      answers := answers.push (n, info.fullHash, info.oleanHash, info.privHash, info.irHash)
    if pendingPriv.size + pendingIR.size > 4 then
      let mut tasks : Array (Task (Except IO.Error Unit)) := Array.emptyWithCapacity (pendingPriv.size + pendingIR.size)
      for (oPath, sPath, pPath, privH) in pendingPriv do
        tasks := tasks.push <| ← IO.asTask do
          let _ ← unsafe getOrBuildPrivIdx idxDir oPath sPath pPath privH
      for (irSigPath, irPath, irH) in pendingIR do
        tasks := tasks.push <| ← IO.asTask do
          let _ ← unsafe getOrBuildIRIdx idxDir irSigPath irPath irH
      for t in tasks do
        let _ ← IO.wait t
    else
      for (oPath, sPath, pPath, privH) in pendingPriv do
        let _ ← unsafe getOrBuildPrivIdx idxDir oPath sPath pPath privH
      for (irSigPath, irPath, irH) in pendingIR do
        let _ ← unsafe getOrBuildIRIdx idxDir irSigPath irPath irH
    return some {ownInputs, reads, imports := answers, recheckConflicts := false}

/-- Check one read record against the merged diffs. Returns `false` if affected/vetoed. -/
@[inline] def readRecordUnaffected (k : Nat) (key : String) (extra? : Option String)
    (localModules : Std.HashSet String) (effects : ToolchainReadEffects)
    (changedMods : Std.HashSet String) (changedOwnerExts : Std.HashSet (String × String))
    (merged : ModuleDiff) : Bool :=
  match k with
  | 0 | 1 | 7 | 26 =>
    !merged.sigChanged.contains key
  | 2 | 5 =>
    !(merged.sigChanged.contains key || merged.infoChanged.contains key)
  | 3 | 6 | 20 =>
    !(merged.sigChanged.contains key || merged.infoChanged.contains key || merged.bodyChanged.contains key)
  | 4 =>
    !merged.extWholeChanged.contains key
  | 9 =>
    match extra? with
    | none => true
    | some owner =>
      if localModules.contains owner then
        !(merged.sigChanged.contains key || merged.infoChanged.contains key || merged.bodyChanged.contains key ||
          merged.extKeysChanged.contains ("Lean.IR.declMapExt", key) ||
          merged.extKeysChanged.contains ("Lean.IR.declMapExt", key ++ "._boxed"))
      else
        effects.syntaxOnly[key]? == some owner
  | 13 =>
    match extra? with
    | some ext => !merged.extKeysChanged.contains (ext, key)
    | none => false
  | 17 =>
    match extra? with
    | some ext => !changedOwnerExts.contains (key, ext)
    | none => false
  | 15 =>
    match extra? with
    | some owner =>
      if localModules.contains owner then
        effects.isolatedInitializers.contains owner && !changedMods.contains owner
      else true
    | none => false
  | 16 =>
    !localModules.contains key
  | 18 | 22 =>
    if localState key || (k == 22 && (key == specializationExt || key == "_private.Lean.ExtraModUses.0.Lean.extraModUses")) then true
    else !merged.extWholeChanged.contains key
  | 19 =>
    !merged.extKeysChanged.contains (axiomExt, key)
  | 23 =>
    !merged.extKeysChanged.contains (specializationExt, key)
  | 24 =>
    !((key == "[anonymous]" && merged.anyNameChanged) || merged.changedSuffixes.contains key)
  | 25 =>
    if reviewedExtension key then true
    else !merged.extWholeChanged.contains key
  | 11 =>
    !(merged.extKeysChanged.contains ("Lean.Meta.instanceExtension", key) ||
      merged.extKeysChanged.contains ("Lean.Meta.instanceExtension", "_discr_star"))
  | 12 | 14 => true
  | _ => false

/-- Fast binary scanner for `"LMR1"` `.olean.reads`. -/
def readsUnaffectedByDiffsBin (data : ByteArray) (localModules : Std.HashSet String)
    (effects : ToolchainReadEffects) (changedMods : Std.HashSet String)
    (changedOwnerExts : Std.HashSet (String × String))
    (merged : ModuleDiff) : Bool := Id.run do
  let mut r : IdxCodec.Reader := {data, pos := 4}
  let some (numExts, r1) := IdxCodec.readU32 r | return false
  r := r1
  let mut exts := Array.emptyWithCapacity numExts.toNat
  for _ in [:numExts.toNat] do
    let some (s, r') := IdxCodec.readStr r | return false
    r := r'
    exts := exts.push s
  let some (numRecs, r2) := IdxCodec.readU32 r | return false
  r := r2
  for _ in [:numRecs.toNat] do
    let some (kind, r1) := IdxCodec.readU8 r | return false
    let some (extId, r2) := IdxCodec.readU8 r1 | return false
    let some (hasExtra, r3) := IdxCodec.readU8 r2 | return false
    let some (key, r4) := IdxCodec.readStr r3 | return false
    r := r4
    let extra? ←
      if hasExtra != 0 then
        let some (s, r5) := IdxCodec.readStr r | return false
        r := r5
        pure (some s)
      else if kind == 13 then
        pure exts[extId.toNat]?
      else
        pure none
    unless readRecordUnaffected kind.toNat key extra? localModules effects changedMods changedOwnerExts merged do
      return false
  return true

/-- Stream `readsFile` and return `true` iff no recorded read is affected by the merged diffs. -/
def readsUnaffectedByDiffs (readsFile : FilePath) (localModules : Std.HashSet String)
    (effects : ToolchainReadEffects) (changedMods : Std.HashSet String)
    (changedOwnerExts : Std.HashSet (String × String))
    (merged : ModuleDiff) : IO Bool := do
  let bytes ← IO.FS.readBinFile readsFile
  if bytes.size ≥ 4 && bytes[0]! == 0x4c && bytes[1]! == 0x4d && bytes[2]! == 0x52 && bytes[3]! == 0x31 then
    return readsUnaffectedByDiffsBin bytes localModules effects changedMods changedOwnerExts merged
  let handle ← IO.FS.Handle.mk readsFile .read
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    let line := if line.endsWith "\n" then line.dropEnd 1 |>.toString else line
    let some (k, key, extra?) ← (do
      if line.startsWith "[" then
        let .ok json := Json.parse line | return none
        let .ok row := json.getArr? | return none
        let some (Json.num tag) := row[1]? | return none
        let some (Json.str key) := row[2]? | return none
        let .ok k := (Json.num tag).getNat? | return none
        let extra? := match row[3]? with
          | some (Json.str s) => some s
          | _ => none
        return some (k, key, extra?)
      else
        match line.split '\t' |>.toStringList with
        | [kStr, key] =>
          let some k := kStr.toNat? | return none
          return some (k, key, none)
        | [kStr, key, extra] =>
          let some k := kStr.toNat? | return none
          return some (k, key, some extra)
        | _ => return none)
      | return false
    unless readRecordUnaffected k key extra? localModules effects changedMods changedOwnerExts merged do
      return false
  return true

/-- Check whether an existing module's recorded reads are unaffected by changed imports using Δ-index diffs. -/
public def checkModuleReadTrace? (idxDir : FilePath) (ownInputs : Hash) (readsFile : FilePath)
    (imports : NameMap ImportArtifacts) (direct : Array Import) (prior : ModuleReadTrace)
    (isModule : Bool := false) (metaImports : NameSet := {}) : JobM (Option ModuleReadTrace) := do
  try
    go
  catch e =>
    dropLogFrom e
    return none
where
  go : JobM (Option ModuleReadTrace) := do
    if prior.ownInputs != ownInputs then return none
    unless ← readsFile.pathExists do return none
    let reads ← computeFileHash readsFile
    if prior.reads != reads then return none
    let inputs := imports.toArray
    if inputs.isEmpty || prior.imports.size != inputs.size then return none
    let mut answers := Array.emptyWithCapacity inputs.size
    let mut importPaths : Array (Option FilePath × Hash) := Array.emptyWithCapacity inputs.size
    let mut changedOleans : Array (Name × Hash × Hash × FilePath) := #[]
    let mut changedPrivs : Array (Name × Hash × Hash × FilePath × FilePath × FilePath) := #[]
    let mut changedIRs : Array (Name × Hash × Hash × FilePath × FilePath) := #[]
    for (n, arts) in inputs, i in [:inputs.size] do
      let isImportAll := isModule && arts.oleanPrivate?.isSome
      let needsMeta := isModule && metaImports.contains n
      let some info ← computeImportHashes arts isModule isImportAll needsMeta
        | return none
      if isImportAll then
        importPaths := importPaths.push (none, info.privHash)
      else
        importPaths := importPaths.push (some info.oleanPath, info.oleanHash)
      let (oldN, oldFull, oldOleanH, oldPrivH, oldIrH) := prior.imports[i]!
      if oldN != n then return none
      if oldFull == info.fullHash then
        answers := answers.push (oldN, oldFull, oldOleanH, oldPrivH, oldIrH)
      else
        if oldOleanH != info.oleanHash then
          changedOleans := changedOleans.push (n, oldOleanH, info.oleanHash, info.oleanPath)
        if isImportAll && oldPrivH != info.privHash then
          let some (oPath, sPath, pPath) := info.privPaths? | return none
          changedPrivs := changedPrivs.push (n, oldPrivH, info.privHash, oPath, sPath, pPath)
        if (isImportAll || needsMeta) && oldIrH != info.irHash then
          let some (irSigPath, irPath) := info.irPaths? | return none
          changedIRs := changedIRs.push (n, oldIrH, info.irHash, irSigPath, irPath)
        answers := answers.push (n, info.fullHash, info.oleanHash, info.privHash, info.irHash)
    if changedOleans.isEmpty && changedPrivs.isEmpty && changedIRs.isEmpty then
      return some {ownInputs, reads, imports := answers, recheckConflicts := prior.recheckConflicts}
    let mut diffs : Array (String × ModuleDiff) := Array.emptyWithCapacity (changedOleans.size + changedPrivs.size + changedIRs.size)
    let mut changedMods : Std.HashSet String := {}
    for (n, oldOleanH, newOleanH, newPath) in changedOleans do
      let some d ← unsafe getCachedDiff idxDir oldOleanH newOleanH newPath | return none
      if d.importsChanged || d.unreviewedExtChanged then return none
      let modStr := n.toString
      diffs := diffs.push (modStr, d)
      changedMods := changedMods.insert modStr
    for (n, oldPrivH, newPrivH, oPath, sPath, pPath) in changedPrivs do
      let some d ← unsafe getCachedPrivDiff idxDir oldPrivH newPrivH oPath sPath pPath | return none
      if d.importsChanged || d.unreviewedExtChanged then return none
      let modStr := n.toString
      diffs := diffs.push (modStr, d)
      changedMods := changedMods.insert modStr
    for (n, oldIrH, newIrH, irSigPath, irPath) in changedIRs do
      let some d ← unsafe getCachedIRDiff idxDir oldIrH newIrH irSigPath irPath | return none
      if d.importsChanged || d.unreviewedExtChanged then return none
      let modStr := n.toString
      diffs := diffs.push (modStr, d)
      changedMods := changedMods.insert modStr
    let (merged, changedOwnerExts) : ModuleDiff × Std.HashSet (String × String) := Id.run do
      let mut ownerExts : Std.HashSet (String × String) := {}
      if diffs.size == 1 then
        let (modStr, d) := diffs[0]!
        for ext in d.extWholeChanged do
          ownerExts := ownerExts.insert (modStr, ext)
        return (d, ownerExts)
      let mut m : ModuleDiff := {}
      for (modStr, d) in diffs do
        m := { m with
          declsChanged := m.declsChanged || d.declsChanged
          anyNameChanged := m.anyNameChanged || d.anyNameChanged
          addedNames := d.addedNames.fold (init := m.addedNames) (·.insert ·)
          sigChanged := d.sigChanged.fold (init := m.sigChanged) (·.insert ·)
          infoChanged := d.infoChanged.fold (init := m.infoChanged) (·.insert ·)
          bodyChanged := d.bodyChanged.fold (init := m.bodyChanged) (·.insert ·)
          changedSuffixes := d.changedSuffixes.fold (init := m.changedSuffixes) (·.insert ·)
          extWholeChanged := d.extWholeChanged.fold (init := m.extWholeChanged) (·.insert ·)
          extKeysChanged := d.extKeysChanged.fold (init := m.extKeysChanged) (·.insert ·)
        }
        for ext in d.extWholeChanged do
          ownerExts := ownerExts.insert (modStr, ext)
      return (m, ownerExts)
    let effects ← toolchainReadEffects (← getLeanInstall)
    let localModules : Std.HashSet String := inputs.foldl (init := {}) fun s (n, _) => s.insert n.toString
    unless ← readsUnaffectedByDiffs readsFile localModules effects changedMods changedOwnerExts merged do
      return none
    let touchedArr : Array String := Id.run do
      let mut s : Std.HashSet String := {}
      for n in merged.addedNames do
        if !n.startsWith "_private." then s := s.insert n
      for n in merged.sigChanged do
        if !n.startsWith "_private." then s := s.insert n
      for n in merged.infoChanged do
        if !n.startsWith "_private." then s := s.insert n
      for n in merged.bodyChanged do
        if !n.startsWith "_private." then s := s.insert n
      return s.toArray
    if !touchedArr.isEmpty then
      if ← unsafe hasTouchedImportNameConflict idxDir importPaths touchedArr merged.addedNames then
        unless ← importsConflictFree direct imports (isModule := isModule) do return none
    return some {ownInputs, reads, imports := answers, recheckConflicts := false}

def pushStrSet (b : ByteArray) (s : Std.HashSet String) : ByteArray := Id.run do
  let mut b := IdxCodec.pushU32 b s.size.toUInt32
  for v in s do
    b := IdxCodec.pushStr b v
  return b

def pushStrPairSet (b : ByteArray) (s : Std.HashSet (String × String)) : ByteArray := Id.run do
  let mut b := IdxCodec.pushU32 b s.size.toUInt32
  for (x, y) in s do
    b := IdxCodec.pushStr (IdxCodec.pushStr b x) y
  return b

def pushStrMap (b : ByteArray) (m : Std.HashMap String String) : ByteArray := Id.run do
  let mut b := IdxCodec.pushU32 b m.size.toUInt32
  for (k, v) in m do
    b := IdxCodec.pushStr (IdxCodec.pushStr b k) v
  return b

def writeProofDiffFile (path : FilePath)
    (localModules changedMods : Std.HashSet String)
    (changedOwnerExts : Std.HashSet (String × String))
    (effects : ToolchainReadEffects) (merged : ModuleDiff) : IO Unit := do
  let mut b := ByteArray.emptyWithCapacity 1024
  b := IdxCodec.pushU32 b 0x3144504C -- "LPD1"
  b := b.push (if merged.anyNameChanged then 1 else 0)
  b := pushStrSet b merged.sigChanged
  b := pushStrSet b merged.infoChanged
  b := pushStrSet b merged.bodyChanged
  b := pushStrSet b merged.changedSuffixes
  b := pushStrSet b merged.extWholeChanged
  b := pushStrPairSet b merged.extKeysChanged
  b := pushStrSet b localModules
  b := pushStrSet b changedMods
  b := pushStrPairSet b changedOwnerExts
  b := pushStrMap b effects.syntaxOnly
  b := pushStrSet b effects.isolatedInitializers
  IO.FS.writeBinFile path b

/--
Compute the merged Δ-diff of changed imports for per-theorem proof reuse inside `lean`
and write it to `diffFile` in `"LPD1"` binary format. Returns `true` if `diffFile` was written.
-/
public def prepareProofDiff? (idxDir : FilePath) (imports : NameMap ImportArtifacts)
    (prior? : Option ModuleReadTrace) (diffFile : FilePath)
    (isModule : Bool := false) (metaImports : NameSet := {}) : JobM Bool := do
  try
    go
  catch e =>
    dropLogFrom e
    return false
where
  go : JobM Bool := do
    let inputs := imports.toArray
    let effects ← toolchainReadEffects (← getLeanInstall)
    let localModules : Std.HashSet String := inputs.foldl (init := {}) fun s (n, _) => s.insert n.toString
    if inputs.isEmpty then
      writeProofDiffFile diffFile localModules {} {} effects {}
      return true
    let some prior := prior? | return false
    if prior.imports.size != inputs.size then return false
    let mut changedOleans : Array (Name × Hash × Hash × FilePath) := #[]
    let mut changedPrivs : Array (Name × Hash × Hash × FilePath × FilePath × FilePath) := #[]
    let mut changedIRs : Array (Name × Hash × Hash × FilePath × FilePath) := #[]
    for (n, arts) in inputs, i in [:inputs.size] do
      let isImportAll := isModule && arts.oleanPrivate?.isSome
      let needsMeta := isModule && metaImports.contains n
      let some info ← computeImportHashes arts isModule isImportAll needsMeta
        | return false
      let (oldN, oldFull, oldOleanH, oldPrivH, oldIrH) := prior.imports[i]!
      if oldN != n then return false
      if oldFull != info.fullHash then
        if oldOleanH != info.oleanHash then
          changedOleans := changedOleans.push (n, oldOleanH, info.oleanHash, info.oleanPath)
        if isImportAll && oldPrivH != info.privHash then
          let some (oPath, sPath, pPath) := info.privPaths? | return false
          changedPrivs := changedPrivs.push (n, oldPrivH, info.privHash, oPath, sPath, pPath)
        if (isImportAll || needsMeta) && oldIrH != info.irHash then
          let some (irSigPath, irPath) := info.irPaths? | return false
          changedIRs := changedIRs.push (n, oldIrH, info.irHash, irSigPath, irPath)
    if changedOleans.isEmpty && changedPrivs.isEmpty && changedIRs.isEmpty then
      writeProofDiffFile diffFile localModules {} {} effects {}
      return true
    let mut diffs : Array (String × ModuleDiff) := Array.emptyWithCapacity (changedOleans.size + changedPrivs.size + changedIRs.size)
    let mut changedMods : Std.HashSet String := {}
    for (n, oldOleanH, newOleanH, newPath) in changedOleans do
      let some d ← unsafe getCachedDiff idxDir oldOleanH newOleanH newPath | return false
      if d.importsChanged || d.unreviewedExtChanged then return false
      let modStr := n.toString
      diffs := diffs.push (modStr, d)
      changedMods := changedMods.insert modStr
    for (n, oldPrivH, newPrivH, oPath, sPath, pPath) in changedPrivs do
      let some d ← unsafe getCachedPrivDiff idxDir oldPrivH newPrivH oPath sPath pPath | return false
      if d.importsChanged || d.unreviewedExtChanged then return false
      let modStr := n.toString
      diffs := diffs.push (modStr, d)
      changedMods := changedMods.insert modStr
    for (n, oldIrH, newIrH, irSigPath, irPath) in changedIRs do
      let some d ← unsafe getCachedIRDiff idxDir oldIrH newIrH irSigPath irPath | return false
      if d.importsChanged || d.unreviewedExtChanged then return false
      let modStr := n.toString
      diffs := diffs.push (modStr, d)
      changedMods := changedMods.insert modStr
    let (merged, changedOwnerExts) : ModuleDiff × Std.HashSet (String × String) := Id.run do
      let mut ownerExts : Std.HashSet (String × String) := {}
      if diffs.size == 1 then
        let (modStr, d) := diffs[0]!
        for ext in d.extWholeChanged do
          ownerExts := ownerExts.insert (modStr, ext)
        return (d, ownerExts)
      let mut m : ModuleDiff := {}
      for (modStr, d) in diffs do
        m := { m with
          declsChanged := m.declsChanged || d.declsChanged
          anyNameChanged := m.anyNameChanged || d.anyNameChanged
          addedNames := d.addedNames.fold (init := m.addedNames) (·.insert ·)
          sigChanged := d.sigChanged.fold (init := m.sigChanged) (·.insert ·)
          infoChanged := d.infoChanged.fold (init := m.infoChanged) (·.insert ·)
          bodyChanged := d.bodyChanged.fold (init := m.bodyChanged) (·.insert ·)
          changedSuffixes := d.changedSuffixes.fold (init := m.changedSuffixes) (·.insert ·)
          extWholeChanged := d.extWholeChanged.fold (init := m.extWholeChanged) (·.insert ·)
          extKeysChanged := d.extKeysChanged.fold (init := m.extKeysChanged) (·.insert ·)
        }
        for ext in d.extWholeChanged do
          ownerExts := ownerExts.insert (modStr, ext)
      return (m, ownerExts)
    writeProofDiffFile diffFile localModules changedMods changedOwnerExts effects merged
    return true
