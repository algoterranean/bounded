import StandardEscape2589
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

-- Literal free B,K. Does there exist *any* covering bound for K?
def noWindowD : DFormula :=
  .neg (.ex (substF (fun i=>if i=0 then .var 0 else .var 2) windowD))

theorem noWindow_eval (B K:A.α):
    feval A (windowEnv A B K) noWindowD ↔ ¬∃x,Covers A P K x := by
  rw [←feval_expanded A C0]
  unfold noWindowD
  change (¬∃x,feval E (push x (windowEnv A B K)) (substF _ windowD))↔_
  have he (x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  have hx (x:A.α):feval E (push x (windowEnv A B K))
      (substF (fun i=>if i=0 then .var 0 else .var 2) windowD)↔Covers A P K x:=by
    rw [Arithmetic.substF_eval,he,window_eval A P]
  exact not_congr (exists_congr hx)

-- Critical distinction: arbitrary first-order definability permits this
-- totalization by a default, without any effective branch-selection procedure.
def totalWindowD : DFormula :=
  dor leastWindowD (dand (.eq (.var 0) .zero) noWindowD)

theorem totalWindow_eval (B K:A.α):
    feval A (windowEnv A B K) totalWindowD ↔
      (Covers A P K B∧∀x,ltP A x B→¬Covers A P K x)∨
      (B=A.zero∧¬∃x,Covers A P K x) := by
  unfold totalWindowD
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,leastWindow_eval A P,noWindow_eval A P]
  rfl

include P in
theorem totalWindow_total (K:A.α):
    ∃B,feval A (windowEnv A B K) totalWindowD ∧
      ∀w,feval A (windowEnv A w K) totalWindowD→w=B := by
  classical
  by_cases h:∃B,Covers A P K B
  · obtain ⟨B,hB,hu⟩:=leastWindow_total A P K h
    refine ⟨B,?_ ,?_⟩
    · exact (totalWindow_eval A P _ _).mpr (Or.inl ((leastWindow_eval A P _ _).mp hB))
    · intro w hw
      rcases (totalWindow_eval A P _ _).mp hw with h'|h'
      · exact hu w ((leastWindow_eval A P _ _).mpr h')
      · exact False.elim (h'.2 h)
  · refine ⟨A.zero,(totalWindow_eval A P _ _).mpr (Or.inr ⟨rfl,h⟩),?_⟩
    intro w hw
    rcases (totalWindow_eval A P _ _).mp hw with h'|h'
    · exact False.elim (h ⟨w,h'.1⟩)
    · exact h'.1

theorem totalWindow_modelTotal : ModelTotal totalWindowD :=
  fun M PM K=>totalWindow_total M PM K

theorem totalWindow_covers_of_negative (ρ:A.Env) (hneg:¬feval A ρ PA_TDec)
    (B K:A.α) (h:feval A (windowEnv A B K) totalWindowD):
    Covers A P K B := by
  obtain ⟨w,hw⟩:=(negative_iff_uniform_windows A P ρ).mp hneg K
  rcases (totalWindow_eval A P _ _).mp h with h'|h'
  · exact h'.1
  · exact False.elim (h'.2 ⟨w,hw⟩)

theorem no_standard_escape_of_PneNP (hne:¬PNP.Complexity.PeqNP):
    ¬SurvivorEscape := by
  intro hs
  obtain ⟨K,B,e,d,hg,he,hd,hpos,hsurvive⟩:=hs totalWindowD totalWindow_modelTotal
  have hn:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec:=
    fun h=>hne ((standard_named_PeqNP (fun _=>(0:Nat))).mp h)
  have hc:=totalWindow_covers_of_negative StandardNat StandardNat_PA _ hn B K hg
  exact ((standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hsurvive⟩) hc

-- The old sufficient premise is actually equivalent to standard P=NP.
theorem old_escape_iff_PeqNP : SurvivorEscape ↔ PNP.Complexity.PeqNP := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hn=>no_standard_escape_of_PneNP hn h)
  · intro hp f hf
    have hd:= (standard_named_PeqNP (fun _=>(0:Nat))).mpr hp
    have hno:¬∀K,∃B,Covers StandardNat StandardNat_PA K B:=by
      intro h
      exact (negative_iff_uniform_windows StandardNat StandardNat_PA (fun _=>(0:Nat))).mpr h hd
    obtain ⟨K,hK⟩:=Classical.not_forall.mp hno
    obtain ⟨B,hB,_⟩:=hf StandardNat StandardNat_PA K
    have hnot:¬Covers StandardNat StandardNat_PA K B:=fun h=>hK ⟨B,h⟩
    obtain ⟨e,d,he,hdd,hpos,hs⟩:=(standard_not_covers_iff K B).mp hnot
    exact ⟨K,B,e,d,hB,he,hdd,hpos,hs⟩

#print axioms noWindow_eval
#print axioms totalWindow_eval
#print axioms totalWindow_total
#print axioms totalWindow_modelTotal
#print axioms totalWindow_covers_of_negative
#print axioms no_standard_escape_of_PneNP
#print axioms old_escape_iff_PeqNP
end ATG.PAResearch.L2597
