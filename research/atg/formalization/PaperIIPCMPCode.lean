import PaperIIPCMCompleteLog
import Mathlib.Computability.PartrecCode

/-! Actual ordinary partial-recursive numeric programs. Mathlib's
code/evaln is a primitive-recursive bounded-depth evaluator, not an
elementary elapsed-time clock. This removes the supplied bounded
simulation interface from the numeric branch of the macro event log. -/
namespace ATG.PaperII.PCMPCode
open PCMFiniteLog PCMDovetail PCMCompleteLog
open Nat.Partrec

noncomputable def numericValue (codes : Nat → Code) (r j : Nat) : Option Nat := by
  classical
  exact if h : (Code.eval (codes r) j).Dom then some ((Code.eval (codes r) j).get h) else none

def numericStep (codes : Nat → Code) (r j s : Nat) : Option Nat :=
  Code.evaln s (codes r) j

theorem numericValue_iff (codes : Nat → Code) (r j B : Nat) :
    numericValue codes r j = some B ↔ B ∈ Code.eval (codes r) j := by
  classical
  unfold numericValue
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun hB => ⟨h,hB⟩,fun hB => hB.2⟩
  · rename_i h
    exact ⟨fun hb => by contradiction,fun hb => False.elim (h hb.1)⟩

theorem numericStep_sound (codes : Nat → Code) (r j s B : Nat)
    (h : numericStep codes r j s = some B) :
    numericValue codes r j = some B := by
  apply (numericValue_iff codes r j B).mpr
  apply Code.evaln_sound
  exact h

theorem numericStep_complete (codes : Nat → Code) (r j B : Nat)
    (h : numericValue codes r j = some B) :
    ∃ s, numericStep codes r j s = some B := by
  exact Code.evaln_complete.mp ((numericValue_iff codes r j B).mp h)

noncomputable def actualMacroLog (codes : Nat → Code)
    (S : Nat → Nat → Bool) (Q : Nat → Nat → Word → Word → Bool)
    (V : Word → Word → Bool) (h : Nat → Nat → Word) :
    Log (conflict S Q V h) (numericValue codes) :=
  macroLog S Q V h _ _ (numericStep_sound codes) (numericStep_complete codes)

#print axioms numericValue_iff
#print axioms numericStep_sound
#print axioms numericStep_complete
#print axioms actualMacroLog
end ATG.PaperII.PCMPCode
