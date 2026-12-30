import AlternativeD2549
import RawBound2573
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "I" => expanded_induction A C0
local notation "B" => expanded_beta A C0
local notation "L" => expanded_length_laws A C0
local notation "M" => actual_PA_words A P

theorem power_zero_graph (b y:A.α) (h:PowGraph A P b A.zero y): y=oneA A := by
  obtain ⟨a,c,hs,hy⟩:=h
  exact hy.symm.trans hs.1

theorem power_next_graph (b k y:A.α) (h:PowGraph A P b (A.succ k) y):
    ∃u,PowGraph A P b k u∧y=A.mul b u := by
  obtain ⟨a,c,hseq,hy⟩:=h
  refine ⟨beta E a c k,⟨a,c,⟨hseq.1,?_⟩,rfl⟩,?_⟩
  · intro i hi;exact hseq.2 i ((lt_succ_cases A C0 _ _).mpr (Or.inl hi))
  · exact hy.symm.trans (hseq.2 k (lt_self_succ A C0 _))

theorem half_lt_double (x y:A.α):
    ltP A x (A.mul (twoA A) y)↔ltP A ((Q).half x) y := by
  have hg:=intended_div_graph A C0 x (twoA A) (succ_pos A C0 _)
  have he:x=A.add (A.mul (twoA A) ((Q).half x)) ((E).rem x (twoA A)):=hg.1
  have hr:ltP A ((E).rem x (twoA A)) (twoA A):=hg.2
  constructor
  · intro hx
    by_contra hn
    have hle:=not_lt_le A C0 _ _ hn
    have hm:=mul_mono_left A C0 _ _ (twoA A) hle
    have hx':leP A (A.mul (twoA A) ((Q).half x)) x:=by
      have hh:=add_ge_left A (A.mul (twoA A) ((Q).half x)) ((E).rem x (twoA A))
      exact (congrArg (leP A (A.mul (twoA A) ((Q).half x))) he.symm) ▸ hh
    exact lt_not_le A C0 _ _ hx (le_trans A C0 _ _ _ hm hx')
  · intro hq
    have hle:leP A (A.succ ((Q).half x)) y:=(succ_le_lt A C0 _ _).mpr hq
    have hm:=mul_mono_left A C0 _ _ (twoA A) hle
    have ht:=add_lt_mono_left A C0 _ _ (A.mul (twoA A) ((Q).half x)) hr
    rw [←he,←(C0).mulS] at ht
    exact lt_le_trans A C0 _ _ _ ht hm

-- Literal PA invariant quantifies all numerical x and exponent outputs y.
def powLenD : DFormula :=
  .all (.all (.imp (powAt twoT (.var 2) (.var 0))
    (ATG.PAResearch.L2549.iffD (dlt (.var 1) (.var 0)) (divAt (.var 1) (.var 2) .zero))))

theorem powLenD_eval (k:A.α) (ρ:A.Env):
    feval E (push k ρ) powLenD ↔
      ∀x y,PowGraph A P (twoA A) k y→(ltP A x y↔divRel E Q x k A.zero) := by
  unfold powLenD
  change (∀x y,feval E (push y (push x (push k ρ))) (powAt _ _ _)→
    feval E (push y (push x (push k ρ))) (ATG.PAResearch.L2549.iffD _ _))↔_
  have hpow (x y:A.α):feval E (push y (push x (push k ρ))) (powAt twoT (.var 2) (.var 0))↔
      PowGraph A P (twoA A) k y:=by
    rw [feval_expanded A C0,powAt_eval A P]
    rfl
  have hiff (x y:A.α):feval E (push y (push x (push k ρ))) (ATG.PAResearch.L2549.iffD (dlt (.var 1) (.var 0)) (divAt (.var 1) (.var 2) .zero))↔
      (ltP A x y↔divRel E Q x k A.zero):=by
    unfold ATG.PAResearch.L2549.iffD
    rw [Arithmetic.dand_eval]
    change ((feval E _ (dlt _ _)→feval E _ (divAt _ _ _))∧
      (feval E _ (divAt _ _ _)→feval E _ (dlt _ _)))↔_
    rw [Arithmetic.dlt_eval E H,divAt_eval A P]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  simp only [hpow,hiff]
  rfl

theorem numeric_lt_power_iff (x k y:A.α) (hp:PowGraph A P (twoA A) k y):
    ltP A x y↔divRel E Q x k A.zero := by
  let ρ:A.Env:=fun _=>A.zero
  have hb:feval E (push A.zero ρ) powLenD := by
    apply (powLenD_eval A P _ _).mpr
    intro x y hp
    rw [power_zero_graph A P _ _ hp,div_at_zero A P]
    change ltP A x (A.succ A.zero)↔A.zero=x
    constructor
    · intro h
      rcases (lt_succ_cases A C0 _ _).mp h with hh|hh
      · exact False.elim (not_lt_zero A C0 _ hh)
      · exact hh.symm
    · intro h
      rw [←h]
      exact succ_pos A C0 _
  have hs (k:A.α) (hk:feval E (push k ρ) powLenD):feval E (push (A.succ k) ρ) powLenD:=by
    apply (powLenD_eval A P _ _).mpr
    intro x y hp
    obtain ⟨u,hu,he⟩:=power_next_graph A P _ _ _ hp
    rw [he,half_lt_double A P,half_shift A P]
    exact (powLenD_eval A P _ _).mp hk _ _ hu
  exact (powLenD_eval A P _ _).mp (I powLenD ρ hb hs k) x y hp

theorem length_le_div_zero (x k:A.α) (h:leP A ((M).length x) k):
    divRel E Q x k A.zero := by
  by_cases hx:x=A.zero
  · subst x
    obtain ⟨y,a,c,ha,hy⟩:=div_internal_total E H B I Q A.zero k
    exact ⟨a,c,ha,(div_zero_all E H I Q L k a c ha k (ATG.PAResearch.L2525.le_refl A C0 _)).symm⟩
  · obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L x hx
    have hlen:A.succ i=(M).length x:=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨i,rfl,hi⟩)
    have hik:ltP A i k:=(succ_le_lt A C0 _ _).mp (hlen.symm ▸ h)
    obtain ⟨a,c,ha,hend⟩:=hi
    obtain ⟨y,r,s,hr,hy⟩:=div_internal_total E H B I Q x k
    have hsame:=histories_unique E H I i a c r s (fun _ q=>(Q).half q)
      (ha.1.trans hr.1.symm) ha.2 (fun j hj=>hr.2 j (lt_trans A C0 _ _ _ hj hik)) i
      (ATG.PAResearch.L2525.le_refl A C0 _)
    have hone:beta E r s i=oneA A:=hsame.symm.trans hend.symm
    exact ⟨r,s,hr,(div_zero_after_one E H I Q L x k i r s hr hone k (ATG.PAResearch.L2525.le_refl A C0 _) hik).symm⟩

theorem length_numeric_bound (x k y:A.α) (hp:PowGraph A P (twoA A) k y)
    (h:leP A ((M).length x) k):ltP A x y :=
  (numeric_lt_power_iff A P _ _ _ hp).mpr (length_le_div_zero A P _ _ h)

-- Complete finite numerical bound on the actual assignment search.
theorem numeric_sat_finite (z:A.α):
    NumericSat A P z ↔ ∃y,PowGraph A P (twoA A) (A.succ (A.succ ((M).length z))) y ∧
      ∃w,ltP A w y∧Check A P rawCheckD (rawEnv A z w) := by
  constructor
  · intro hs
    obtain ⟨w,hlen,hw⟩:=(numeric_sat_bounded A P z).mp hs
    obtain ⟨y,hg,_⟩:=pow_graph_total_unique A P (twoA A) (A.succ (A.succ ((M).length z)))
    exact ⟨y,hg,w,length_numeric_bound A P _ _ _ hg hlen,hw⟩
  · rintro ⟨_,_,w,_,h⟩
    exact ⟨w,h⟩

#print axioms half_lt_double
#print axioms numeric_lt_power_iff
#print axioms length_numeric_bound
#print axioms numeric_sat_finite
end ATG.PAResearch.L2581
