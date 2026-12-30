import AssignmentCarry2941
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C
local notation "Q" => expanded_half A C

def lowerOnes2941(x i:A.α):Prop:=
  ∀j,ltP A j i→(M).bit j x

-- Split the represented binary word using actual quotient/remainder.
include P in
theorem prependCases2941(x:A.α):
    ∃y,x=prependBit A y A.zero∨x=prependBit A y (oneA A):=by
  let y:=(Q).half x
  let r:=(E).rem x (twoA A)
  have hg:=intended_div_graph A C x (twoA A) (succ_pos A C _)
  change x=A.add (A.mul (twoA A) y) r ∧ ltP A r (twoA A) at hg
  refine ⟨y,?_⟩
  rcases (lt_succ_cases A C r (oneA A)).mp hg.2 with hlt|hone
  · rcases (lt_succ_cases A C r A.zero).mp hlt with hf|hz
    · exact False.elim (not_lt_zero A C _ hf)
    · exact Or.inl (hg.1.trans (by rw [hz];rfl))
  · exact Or.inr (hg.1.trans (by rw [hone];rfl))

include P in
theorem lowerOnes_step2941(x r i:A.α)(hr:r=A.zero∨r=oneA A):
    lowerOnes2941 A P (prependBit A x r) (A.succ i)↔
    r=oneA A∧lowerOnes2941 A P x i:=by
  constructor
  · intro h
    refine ⟨(prepend_bit_zero A P _ _ hr).mp (h _ (succ_pos A C _)),?_⟩
    intro j hj
    apply (prepend_bit_succ A P _ _ _ hr).mp
    apply h
    obtain ⟨d,hd⟩:=hj
    exact ⟨d,by rw [succ_add A C,hd]⟩
  · rintro ⟨he,h⟩ j hj
    rcases zero_or_succ A C j with hz|⟨k,hk⟩
    · rw [hz]
      exact (prepend_bit_zero A P _ _ hr).mpr he
    · rw [hk]
      apply (prepend_bit_succ A P _ _ _ hr).mpr
      apply h
      rw [hk] at hj
      obtain ⟨d,hd⟩:=hj
      rw [succ_add A C] at hd
      exact ⟨d,(C).inj _ _ hd⟩

-- A literal arithmetical formula, no meta-level induction over
-- nonstandard i. In env [x,i], lower bits have internal bounded quantifier.
def lowerD2941:DFormula:=dallBelow (.var 1) (bitD (.var 1) (.var 0))
def flipD2941(p q:DFormula):DFormula:=dor (dand p (.neg q)) (dand (.neg p) q)
def rippleD2941:DFormula:=
  .all (ATG.PAResearch.L2549.iffD (bitD (.succ (.var 0)) (.var 1))
    (flipD2941 (bitD (.var 0) (.var 1)) lowerD2941))

include P in
theorem rippleEval2941(i:A.α)(ρ:A.Env):
    feval E (Arithmetic.push i ρ) rippleD2941↔
    ∀x,((M).bit i (A.succ x)↔
      ((M).bit i x∧¬lowerOnes2941 A P x i)∨
      (¬(M).bit i x∧lowerOnes2941 A P x i)):=by
  unfold rippleD2941
  change (∀x,feval E (Arithmetic.push x (Arithmetic.push i ρ)) (ATG.PAResearch.L2549.iffD _ _))↔_
  apply forall_congr'
  intro x
  unfold ATG.PAResearch.L2549.iffD
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (flipD2941 _ _))∧
    (feval E _ (flipD2941 _ _)→feval E _ (bitD _ _)))↔_
  have hl:feval E (Arithmetic.push x (Arithmetic.push i ρ)) lowerD2941↔lowerOnes2941 A P x i:=by
    unfold lowerD2941 lowerOnes2941
    rw [Arithmetic.dallBelow_eval E H]
    apply forall_congr'
    intro j
    rw [bitD_internal E H Q]
    rfl
  have hf:feval E (Arithmetic.push x (Arithmetic.push i ρ))
      (flipD2941 (bitD (.var 0) (.var 1)) lowerD2941)↔
      (((M).bit i x∧¬lowerOnes2941 A P x i)∨(¬(M).bit i x∧lowerOnes2941 A P x i)):=by
    unfold flipD2941
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
    change ((feval E _ (bitD _ _)∧¬feval E _ lowerD2941)∨
      (¬feval E _ (bitD _ _)∧feval E _ lowerD2941))↔_
    rw [hl,bitD_internal E H Q]
    rfl
  rw [hf,bitD_internal E H Q]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include P in
theorem actualRipple2941(i x:A.α):
    (M).bit i (A.succ x)↔
      ((M).bit i x∧¬lowerOnes2941 A P x i)∨
      (¬(M).bit i x∧lowerOnes2941 A P x i):=by
  let ρ:A.Env:=fun _=>A.zero
  have h0:feval E (Arithmetic.push A.zero ρ) rippleD2941:=by
    apply (rippleEval2941 A P _ _).mpr
    intro z
    have hl:lowerOnes2941 A P z A.zero:=fun j hj=>False.elim (not_lt_zero A C j hj)
    simp only [hl,not_true, and_false, and_true, false_or]
    obtain ⟨y,hy|hy⟩:=prependCases2941 A P z
    · rw [hy]
      have hn:¬(M).bit A.zero (prependBit A y A.zero):=
        fun hb=>(C).noZero _ ((prepend_bit_zero A P _ _ (Or.inl rfl)).mp hb).symm
      simp [hn,(carryZeroBits2941 A P y A.zero).1]
    · rw [hy]
      have hb: (M).bit A.zero (prependBit A y (oneA A)):=
        (prepend_bit_zero A P _ _ (Or.inr rfl)).mpr rfl
      simp [hb,(carryOneBits2941 A P y A.zero).1]
  have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) rippleD2941):
      feval E (Arithmetic.push (A.succ k) ρ) rippleD2941:=by
    apply (rippleEval2941 A P _ _).mpr
    intro z
    obtain ⟨y,hy|hy⟩:=prependCases2941 A P z
    · rw [hy,(carryZeroBits2941 A P y k).2,prepend_bit_succ A P _ _ _ (Or.inl rfl),
        lowerOnes_step2941 A P _ _ _ (Or.inl rfl)]
      have hf:A.zero≠oneA A:=Ne.symm ((C).noZero A.zero)
      simp [hf]
    · rw [hy,(carryOneBits2941 A P y k).2,prepend_bit_succ A P _ _ _ (Or.inr rfl),
        lowerOnes_step2941 A P _ _ _ (Or.inr rfl)]
      simp only [true_and]
      exact (rippleEval2941 A P _ _).mp hk y
  exact (rippleEval2941 A P _ _).mp (I rippleD2941 ρ h0 hs i) x

#print axioms prependCases2941
#print axioms lowerOnes_step2941
#print axioms rippleEval2941
#print axioms actualRipple2941
end ATG.PAResearch.L2781
