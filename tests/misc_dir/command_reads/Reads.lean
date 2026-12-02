import Lean
/-! Check command ownership of asynchronous kernel unfolding and ordinary constant use. -/
def readTarget (n : Nat) := n + 0
theorem kernelUser : readTarget 4 = 4 := by decide +kernel
theorem proofUser : readTarget 4 = 4 := kernelUser

inductive ReadColor where | red | blue

open Lean in
def importedLine : Option Nat := by_elab
  let ranges ← findDeclarationRangesCore? ``Nat
  return toExpr (ranges.map (·.range.pos.line))

open Lean in
def missingRange : Bool := by_elab
  return toExpr (← findDeclarationRangesCore? `missingRangeTarget).isNone

namespace ScopeProbe
def localValue := 1
end ScopeProbe

set_option linter.unusedVariables true in
def persistedWarning (unused : Nat) := 0

open Lean in
def suffixProbe : Bool := by_elab
  let names := (← getEnv).namesEndingWith `missingProbeSuffix
  return toExpr names.isEmpty
