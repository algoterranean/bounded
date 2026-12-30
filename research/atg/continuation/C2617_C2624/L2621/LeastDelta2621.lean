import BadDelta2621
import DeltaClosure2621
import LiteralBounded2621
import WindowGrowth2589
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0}) (P:ModelsPA A)

theorem failure_anyPA (ρ:A.Env):
    feval A ρ failureD↔NumericBad A P (ρ 1) (ρ 2) (ρ 0):=by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  rw [←feval_expanded A C]
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ failureMap=badEnv A (oneA A) (ρ 1) (ρ 2) (ρ 0):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval A P]
  constructor
  · intro h;exact (boolRel_one A P _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

def failurePerm : TS
  | 0=>.var 1
  | 1=>.var 2
  | _=>.var 0

def sigma_not_failure : Sigma (.neg failureD):=
  sigma_equiv (sigma_subst failurePerm (sigma_verdict false)) (fun A P ρ=>by
    change (¬feval A ρ failureD)↔_
    rw [failure_anyPA A P,Arithmetic.substF_eval,actual_verdict_eval A P]
    rfl)

def delta_failure : Delta failureD :=
  ⟨sigma_subst failureMap sigma_bad,sigma_not_failure⟩

def delta_rowWindow : Delta rowWindowD :=
  delta_dall (.var 2) (delta_imp (delta_bounded (.le _ _))
    (delta_dex (.var 1) (delta_subst _ delta_failure)))
def delta_window : Delta windowD :=delta_dall _ (delta_subst _ delta_rowWindow)
def delta_prefix : Delta windowPrefixD :=delta_dall _ (delta_neg (delta_subst _ delta_window))
def delta_least : Delta leastWindowD :=delta_and delta_window delta_prefix

-- Actual matrix syntax now contains no substitution constructors, no
-- arbitrary paid predicate atom, and no unbounded universal quantifier.
noncomputable def literalBadMatrix : LiteralBounded sigma_bad.matrix :=
  normalizeBounded sigma_bad.bounded
noncomputable def literalLeastMatrix : LiteralBounded delta_least.yes.matrix :=
  normalizeBounded delta_least.yes.bounded
noncomputable def literalNotLeastMatrix : LiteralBounded delta_least.no.matrix :=
  normalizeBounded delta_least.no.bounded

include P in
theorem actual_least_sigma1 (ρ:A.Env):
    feval A ρ leastWindowD↔∃w,feval A (push w ρ) delta_least.yes.matrix :=
  delta_least.yes.exact A P ρ

include P in
theorem actual_least_complement_sigma1 (ρ:A.Env):
    ¬feval A ρ leastWindowD↔∃w,feval A (push w ρ) delta_least.no.matrix :=
  delta_least.no.exact A P ρ

#print axioms delta_failure
#print axioms delta_least
#print axioms literalBadMatrix
#print axioms literalLeastMatrix
#print axioms actual_least_sigma1
#print axioms actual_least_complement_sigma1
end ATG.PAResearch.L2621
