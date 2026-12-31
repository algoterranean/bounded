import RunGraph3277
namespace ATG.PAResearch.L3277
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open Arithmetic (feval)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem exactRunYes3277(e F d:A.α):
    feval A (runEnv3277 A (twoA A) e F d) runGraph3277↔NumericTerminal A P true e F d:=by
  rw [runGraphExact3277 A P]
  constructor
  · rintro (⟨he,_,_⟩|⟨he,_⟩|⟨_,hy⟩)
    · exact False.elim (pos_ne_zero A C _ (succ_pos A C _) he)
    · exact False.elim (((strictPA3085 A P _ _).mpr (lt_self_succ A C (oneA A))).2 he.symm)
    · exact hy
  · intro h;exact Or.inr (Or.inr ⟨rfl,h⟩)

include P in
theorem exactRunNo3277(e F d:A.α):
    feval A (runEnv3277 A (oneA A) e F d) runGraph3277↔NumericTerminal A P false e F d:=by
  rw [runGraphExact3277 A P]
  constructor
  · rintro (⟨he,_,_⟩|⟨_,hn⟩|⟨he,_⟩)
    · exact False.elim (pos_ne_zero A C _ (succ_pos A C _) he)
    · exact hn
    · exact False.elim (((strictPA3085 A P _ _).mpr (lt_self_succ A C (oneA A))).2 he)
  · intro h;exact Or.inr (Or.inl ⟨rfl,h⟩)

include P in
theorem actualFunctionalD3277(ρ:A.Env):
    feval A ρ PA_TDec↔
    ∃e d,leP A (oneA A) d∧NumericValid A P e∧∀F,F≠A.zero→
      ((feval A (runEnv3277 A (twoA A) e F d) runGraph3277∧NumericSat A P F)∨
      (feval A (runEnv3277 A (oneA A) e F d) runGraph3277∧¬NumericSat A P F)):=by
  rw [actual_named_PA_nonzero A P]
  simp only [←numeric_valid_exact A P,←numeric_sat_exact A P,←numeric_terminal_exact A P,
    exactRunYes3277 A P,exactRunNo3277 A P]

#print axioms exactRunYes3277
#print axioms exactRunNo3277
#print axioms actualFunctionalD3277
end ATG.PAResearch.L3277
