import ClipPower2541
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def capRowD : DFormula :=
  .ex (dand (dbeta (.var 3) (.var 4) (.var 2) (.var 0))
    (dor (dand (dle (.var 0) (.var 5)) (.eq (.var 1) (.var 0)))
         (dand (dle (.var 5) (.var 0)) (.eq (.var 1) (.var 5)))))

def capRowEnv (r s τ:A.α) : A.Env
  | 0=>r
  | 1=>s
  | _=>τ

theorem capRowD_eval (i v r s τ:A.α) :
    feval A (push v (push i (capRowEnv A r s τ))) capRowD ↔
      v=clip A (beta E r s i) τ := by
  rw [←feval_expanded A C0]
  unfold capRowD
  change (∃x,feval E (push x (push v (push i (capRowEnv A r s τ)))) (dand _ _))↔_
  constructor
  · rintro ⟨x,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dor_eval,Arithmetic.dand_eval,
      Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H] at h
    have hx:x=beta E r s i:=h.1
    have hm:(leP A x τ∧v=x)∨(leP A τ x∧v=τ):=h.2
    rw [←hx]
    exact (min_relation A P _ _ _).mp hm
  · intro h
    refine ⟨beta E r s i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dor_eval,Arithmetic.dand_eval,
      Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
    exact ⟨rfl,(min_relation A P _ _ _).mpr h⟩

include P in
theorem clip_bounded (x τ:A.α) : leP A (clip A x τ) τ := by
  by_cases h:leP A x τ
  · rw [clip_of_le A _ _ h]; exact h
  · rw [clip_of_ge A P _ _ ((ATG.PAResearch.L2525.le_total A C0 _ _).resolve_left h)]
    exact ATG.PAResearch.L2525.le_refl A C0 _

theorem pow_bound_implies_cap (b τ d y:A.α)
    (hb:leP A (oneA A) b) (hτ:leP A (oneA A) τ)
    (hpow:PowGraph A P b d y) (hy:leP A τ y) :
    ∃a c,CapSeq A P b τ d a c := by
  obtain ⟨r,s,hp,hpy⟩:=hpow
  have htot : ∀i,ltP A i (A.succ d)→∃v,feval A
      (push v (push i (capRowEnv A r s τ))) capRowD :=
    fun i _=>⟨clip A (beta E r s i) τ,(capRowD_eval A P _ _ _ _ _).mpr rfl⟩
  obtain ⟨a,c,hcoll⟩:=actual_PA_collect A P capRowD (capRowEnv A r s τ) (A.succ d) htot
  have hc : ∀i,leP A i d→beta E a c i=clip A (beta E r s i) τ := by
    intro i hi
    have hi':ltP A i (A.succ d):=(lt_succ_cases A C0 _ _).mpr
      (by rcases (trichotomy A C0 i d) with h|h|h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (lt_not_le A C0 _ _ h hi))
    exact (capRowD_eval A P _ _ _ _ _).mp (hcoll _ hi')
  refine ⟨a,c,?_,?_,?_,?_⟩
  · rw [hc _ (zero_le A C0 _),hp.1,clip_of_le A _ _ hτ]
  · rw [hc _ (ATG.PAResearch.L2525.le_refl A C0 _),hpy,clip_of_ge A P _ _ hy]
  · intro i hi
    rw [hc i hi]
    exact clip_bounded A P _ _
  · intro i hi
    rw [hc _ ((succ_le_lt A C0 _ _).mpr hi),hc i (lt_le A _ _ hi),hp.2 _ hi,
      clip_mul A P _ _ _ hb]

theorem cap_iff_pow_bound (b τ d:A.α) (hb:leP A (oneA A) b) (hτ:leP A (oneA A) τ) :
    (∃a c,CapSeq A P b τ d a c) ↔ ∃y,PowGraph A P b d y ∧ leP A τ y :=
  ⟨fun ⟨a,c,h⟩=>cap_implies_pow_bound A P b τ d a c hb hτ h,
   fun ⟨y,h,hy⟩=>pow_bound_implies_cap A P b τ d y hb hτ h hy⟩

#print axioms capRowD_eval
#print axioms pow_bound_implies_cap
#print axioms cap_iff_pow_bound
end ATG.PAResearch.L2541
