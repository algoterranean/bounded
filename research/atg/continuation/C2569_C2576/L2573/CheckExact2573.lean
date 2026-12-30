import BoundedChecker2573
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open Arithmetic (feval teval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "I0" => expanded_induction A C0
local notation "G" => actualWordGraphs E H (expanded_beta A C0) I0 Q (expanded_length_laws A C0)

theorem child_env (ρ:A.Env) (n:TS) (v i:A.α):
    Arithmetic.envT E (Arithmetic.push v (Arithmetic.push i ρ)) (childNum n)=
      ATG.TwoSorted.push i (Arithmetic.envT E ρ n) := by
  funext j
  cases j with
  | zero=>rfl
  | succ j=>
    change teval E (Arithmetic.push v (Arithmetic.push i ρ)) (liftT (liftT (n j)))=_
    rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval]
    rfl

theorem checker_exact (p:Formula) (n s:TS) (o:PATerm) (ρ:A.Env):
    feval E ρ (checkD n s p o) ↔
      BoolRel A (teval E ρ o) (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p) := by
  induction p generalizing n s o ρ with
  | falsum=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (by simp [Arithmetic.feval,Arithmetic.teval,Eval])
  | truth=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (by simp [Arithmetic.feval,Arithmetic.teval,Eval])
  | eq a b=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.eq a b) n s ρ)
  | le a b=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.le a b) n s ρ)
  | strEq i j=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.strEq i j) n s ρ)
  | bit t j=>
    rw [checkD,boolD_eval A P]
    exact boolRel_congr A _ (boundedD_model E H Q G (.bit t j) n s ρ)
  | not p ih=>
    rw [checkD]
    change (∃x,feval E (Arithmetic.push x ρ) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,ih,boolD_eval A P,Arithmetic.env_liftMap,Arithmetic.liftT_eval]
    change (∃x,BoolRel A x (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)∧
      BoolRel A (teval E ρ o) (¬x=oneA A))↔BoolRel A (teval E ρ o) (¬Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)
    constructor
    · rintro ⟨x,hx,h⟩
      exact (boolRel_congr A _ (not_congr (boolRel_one A P _ _ hx))).mp h
    · intro h
      obtain ⟨x,hx⟩:=boolRel_total A (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)
      exact ⟨x,hx,(boolRel_congr A _ (not_congr (boolRel_one A P _ _ hx))).mpr h⟩
  | and p q hp hq=>
    rw [checkD]
    apply binaryOpD_eval A P
    · intro x y
      rw [hp,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
    · intro x y
      rw [hq,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
  | or p q hp hq=>
    rw [checkD]
    apply binaryOpD_eval A P
    · intro x y
      rw [hp,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
    · intro x y
      rw [hq,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
  | implies p q hp hq=>
    rw [checkD]
    apply binaryOpD_eval A P
    · intro x y
      rw [hp,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
    · intro x y
      rw [hq,Arithmetic.env_lift2,Arithmetic.env_lift2]
      rfl
  | allLE t p hp=>
    rw [checkD]
    apply quantD_eval A P ρ o true n s t _
      (fun i=>Eval M (ATG.TwoSorted.push i (Arithmetic.envT E ρ n)) (Arithmetic.envT E ρ s) p)
    intro i v
    rw [hp,child_env A P,Arithmetic.env_lift2]
    rfl
  | someLE t p hp=>
    rw [checkD]
    apply quantD_eval A P ρ o false n s t _
      (fun i=>Eval M (ATG.TwoSorted.push i (Arithmetic.envT E ρ n)) (Arithmetic.envT E ρ s) p)
    intro i v
    rw [hp,child_env A P,Arithmetic.env_lift2]
    rfl

-- Total unique numeric graph, with output slot 0 and all former free
-- inputs represented by literal terms in the outer environment.
def checkerGraph (p:Formula) (n s:TS):DFormula :=
  checkD (liftMap n) (liftMap s) p (.var 0)

theorem checker_graph_eval (p:Formula) (n s:TS) (ρ:A.Env) (y:A.α):
    feval E (Arithmetic.push y ρ) (checkerGraph p n s)↔
      BoolRel A y (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p) := by
  unfold checkerGraph
  rw [checker_exact A P,Arithmetic.env_liftMap,Arithmetic.env_liftMap]
  rfl

theorem checker_total_unique (p:Formula) (n s:TS) (ρ:A.Env):
    ∃ y,feval E (Arithmetic.push y ρ) (checkerGraph p n s) ∧
      ∀z,feval E (Arithmetic.push z ρ) (checkerGraph p n s)→z=y := by
  obtain ⟨y,h⟩:=boolRel_total A (Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p)
  exact ⟨y,(checker_graph_eval A P _ _ _ _ _).mpr h,
    fun z hz=>boolRel_unique A _ _ _ ((checker_graph_eval A P _ _ _ _ _).mp hz) h⟩

#print axioms checker_exact
#print axioms checker_total_unique
end ATG.PAResearch.L2573
