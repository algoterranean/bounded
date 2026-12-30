import SigmaBad2621
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 1200000

def verdictMap (v:Bool):TS
  | 0=>if v then .succ .zero else .zero
  | 1=>.var 0
  | 2=>.var 1
  | _=>.var 2

def actualVerdictD (v:Bool):DFormula :=substF (verdictMap v) badD
def sigma_verdict (v:Bool):Sigma (actualVerdictD v):=sigma_subst _ sigma_bad

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

theorem actual_verdict_eval (v:Bool) (ρ:A.Env):
    feval A ρ (actualVerdictD v)↔
      if v then NumericBad A P (ρ 0) (ρ 1) (ρ 2) else ¬NumericBad A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [←feval_expanded A C0]
  unfold actualVerdictD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (verdictMap v)=badEnv A (if v then oneA A else A.zero) (ρ 0) (ρ 1) (ρ 2):=by
    funext i;rcases i with _|_|_|i <;> cases v <;> rfl
  rw [he,badD_eval A P]
  cases v
  · change BoolRel A A.zero _↔¬_
    constructor
    · rintro (⟨_,hz⟩|⟨h,_⟩)
      · exact False.elim ((C0).noZero A.zero hz.symm)
      · exact h
    · intro h;exact Or.inr ⟨h,rfl⟩
  · change BoolRel A (oneA A) _↔_
    constructor
    · intro h;exact (boolRel_one A P _ _ h).mp rfl
    · intro h;exact Or.inl ⟨h,rfl⟩

-- Literal Sigma1 positive AND negative graph in all genuine PA models.
-- One bounded matrix for each output; no reliance on a standard equivalence.
theorem actual_numericBad_sigma1 (ρ:A.Env):
    NumericBad A P (ρ 0) (ρ 1) (ρ 2)↔
      ∃w,feval A (Arithmetic.push w ρ) (sigma_verdict true).matrix :=
  ((actual_verdict_eval A P true ρ).symm).trans ((sigma_verdict true).exact A P ρ)

theorem actual_numericGood_sigma1 (ρ:A.Env):
    ¬NumericBad A P (ρ 0) (ρ 1) (ρ 2)↔
      ∃w,feval A (Arithmetic.push w ρ) (sigma_verdict false).matrix :=
  ((actual_verdict_eval A P false ρ).symm).trans ((sigma_verdict false).exact A P ρ)

#print axioms sigma_verdict
#print axioms actual_verdict_eval
#print axioms actual_numericBad_sigma1
#print axioms actual_numericGood_sigma1
end ATG.PAResearch.L2621
