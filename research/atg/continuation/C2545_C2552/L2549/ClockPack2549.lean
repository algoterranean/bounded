import Comprehension2549
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
open ATG.TwoSorted
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

def addr (τ i j:A.α) : A.α := A.add (A.mul i (A.succ τ)) j
def area (τ d:A.α) : A.α := A.mul (A.succ d) (A.succ τ)

-- Literal old clock cell predicate derived from an independent numerical
-- history: row=i, column=v=beta(a,c,i), both bounded.
def cellD : DFormula :=
  .ex (.ex (dand (dand (dle (.var 1) (.var 3)) (dle (.var 0) (.var 4)))
    (dand (dbeta (.var 5) (.var 6) (.var 1) (.var 0))
       (.eq (.var 2) (.add (.mul (.var 1) (.succ (.var 4))) (.var 0))))))

def cellEnv (d τ a c:A.α) : A.Env
  | 0=>d
  | 1=>τ
  | 2=>a
  | _=>c

theorem cellD_eval (p d τ a c:A.α) :
    feval E (Arithmetic.push p (cellEnv A d τ a c)) cellD ↔
      ∃i v,leP A i d ∧ leP A v τ ∧ v=beta E a c i ∧ p=addr A τ i v := by
  unfold cellD
  change (∃ i v,feval E (Arithmetic.push v (Arithmetic.push i (Arithmetic.push p (cellEnv A d τ a c)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dbeta_eval E H,and_assoc]
  rfl

include P in
theorem addr_bounded (τ d i j:A.α) (hi:leP A i d) (hj:leP A j τ) :
    ltP A (addr A τ i j) (area A τ d) := by
  unfold addr area
  have hj':ltP A j (A.succ τ):=(lt_succ_le A C0 _ _).mpr hj
  have h:=add_lt_mono_left A C0 _ _ (A.mul i (A.succ τ)) hj'
  rw [←succ_mul A C0] at h
  have hsucc:leP A (A.succ i) (A.succ d):=(succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hi)
  have hm:=mul_mono_left A C0 _ _ (A.succ τ) hsucc
  rw [mul_comm A C0 (A.succ τ) (A.succ i),mul_comm A C0 (A.succ τ) (A.succ d)] at hm
  exact lt_le_trans A C0 _ _ _ h hm

include P in
theorem addr_unique (τ i j r v:A.α) (hj:leP A j τ) (hv:leP A v τ)
    (he:addr A τ i j=addr A τ r v) : i=r∧j=v := by
  have h1:DivRel A (addr A τ i j) (A.succ τ) i j := by
    refine ⟨?_,(lt_succ_le A C0 _ _).mpr hj⟩
    unfold addr
    rw [mul_comm A C0 i (A.succ τ)]
  have h2:DivRel A (addr A τ i j) (A.succ τ) r v := by
    refine ⟨?_,(lt_succ_le A C0 _ _).mpr hv⟩
    rw [he]
    unfold addr
    rw [mul_comm A C0 r (A.succ τ)]
  exact div_unique A C0 _ _ _ _ _ _ h1 h2

theorem pack_cap (b τ d a c:A.α) (hτ:leP A (oneA A) τ)
    (hc:CapSeq A P b τ d a c) : ∃W,ClockLocalExact A P b τ d W := by
  obtain ⟨W,hl,hbits,hm⟩:=actual_marked_comprehension A P cellD (area A τ d) (cellEnv A d τ a c)
  have cell (i j:A.α) (hi:leP A i d) (hj:leP A j τ) :
      (M).bit (addr A τ i j) W ↔ j=beta E a c i := by
    rw [hbits _ (addr_bounded A P _ _ _ _ hi hj),cellD_eval A P]
    constructor
    · rintro ⟨r,v,hr,hv,he,haddr⟩
      obtain ⟨hir,hjv⟩:=addr_unique A P _ _ _ _ _ hj hv haddr
      subst r; subst v
      exact he
    · intro he
      exact ⟨i,j,hi,hj,he,rfl⟩
  refine ⟨W,hl,hm,hτ,?_,?_,?_,?_⟩
  · have h:= (cell A.zero (oneA A) (zero_le A C0 _) hτ).mpr hc.1.symm
    unfold addr at h
    rw [zero_mul A C0,zero_add A C0] at h
    exact h
  · exact (cell d τ (ATG.PAResearch.L2525.le_refl A C0 _) (ATG.PAResearch.L2525.le_refl A C0 _)).mpr hc.2.1.symm
  · intro i hi
    exact ⟨beta E a c i,hc.2.2.1 _ hi,fun j hj=>cell i j hi hj⟩
  · intro i hi u hu v hv h1 h2
    have hu':u=beta E a c i:=(cell i u (lt_le A _ _ hi) hu).mp h1
    have hv':v=beta E a c (A.succ i):=(cell _ v ((succ_le_lt A C0 _ _).mpr hi) hv).mp h2
    rw [hv',hu']
    exact hc.2.2.2 _ hi

theorem paid_clock_iff_power (b τ d:A.α) (hb:leP A (oneA A) b) :
    (∃W,Eval M (envClock A P b τ d) (fun _=>W) PaperI.NativeFormula.clockFormula) ↔
      leP A (oneA A) τ ∧ ∃y,PowGraph A P b d y ∧ leP A τ y := by
  constructor
  · rintro ⟨W,hW⟩
    have h:ClockLocalExact A P b τ d W:=(clockFormula_actual_PA A P _ _ _ _).mp hW
    obtain ⟨a,c,hc⟩:=extract_cap A P _ _ _ _ h
    exact ⟨h.2.2.1,cap_implies_pow_bound A P _ _ _ _ _ hb h.2.2.1 hc⟩
  · rintro ⟨hτ,y,h,hbound⟩
    obtain ⟨a,c,hc⟩:=pow_bound_implies_cap A P _ _ _ _ hb hτ h hbound
    obtain ⟨W,hW⟩:=pack_cap A P _ _ _ _ _ hτ hc
    exact ⟨W,(clockFormula_actual_PA A P _ _ _ _).mpr hW⟩

#print axioms cellD_eval
#print axioms addr_unique
#print axioms pack_cap
#print axioms paid_clock_iff_power
end ATG.PAResearch.L2549
