import Ripple2941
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

-- Actual bit-prefix scan, included as a literal formula for arbitrary
-- internal indices. In env [i,x], all actual bits before i are 1.
def prefixOnesD2949:DFormula:=dallBelow (.var 0) (bitD (.var 2) (.var 0))

include P in
theorem prefixOnesExact2949(i x:A.α):
    feval E (Arithmetic.push i (fun _=>x)) prefixOnesD2949↔lowerOnes2941 A P x i:=by
  unfold prefixOnesD2949 lowerOnes2941
  rw [Arithmetic.dallBelow_eval E H]
  apply forall_congr'
  intro j
  rw [bitD_internal E H Q]
  rfl

include P in
theorem firstZero2949(x n:A.α):
    ∃c,leP A c n∧lowerOnes2941 A P x c∧
      (c=n∨¬(M).bit c x):=by
  classical
  by_contra hn
  let ρ:A.Env:=fun _=>x
  have hb:feval E (Arithmetic.push A.zero ρ) prefixOnesD2949:=
    (prefixOnesExact2949 A P _ _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
  -- If no first zero exists, prefix property at every i (until n)
  -- follows by literal induction; beyond n impossible from hypothesis.
  have hs(i:A.α)(hi:feval E (Arithmetic.push i ρ) prefixOnesD2949):
      feval E (Arithmetic.push (A.succ i) ρ) prefixOnesD2949:=by
    have hpre:lowerOnes2941 A P x i:=(prefixOnesExact2949 A P _ _).mp hi
    have hin:ltP A i n:=by
      by_contra hlt
      have hnle:=not_lt_le A C _ _ hlt
      apply hn
      exact ⟨n,le_refl A C _,fun j hj=>hpre j (lt_le_trans A C _ _ _ hj hnle),Or.inl rfl⟩
    have hbit:(M).bit i x:=by
      by_contra hfalse
      exact hn ⟨i,lt_le A _ _ hin,hpre,Or.inr hfalse⟩
    apply (prefixOnesExact2949 A P _ _).mpr
    intro j hj
    rcases (lt_succ_cases A C _ _).mp hj with hlt|he
    · exact hpre j hlt
    · exact he.symm ▸ hbit
  exact hn ⟨n,le_refl A C _,(prefixOnesExact2949 A P _ _).mp (I prefixOnesD2949 ρ hb hs n),Or.inl rfl⟩

-- This arithmetic formula describes the exact assignment tape after i
-- successful true-bit carry microsteps: clear the processed prefix.
-- Env [j,i,x]. Other original bits intact, marker provided by comprehension.
def clearedD2949:DFormula:=
  dand (dle (.var 1) (.var 0)) (bitD (.var 2) (.var 0))

def Cleared2949(x n i y:A.α):Prop:=
  (M).length y=A.succ n∧
  ∀j,ltP A j n→((M).bit j y↔leP A i j∧(M).bit j x)

include P in
theorem clearedExists2949(x n i:A.α):∃y,Cleared2949 A P x n i y:=by
  let ρ:A.Env:=Arithmetic.push i (fun _=>x)
  obtain ⟨y,hlen,hbits,_⟩:=actual_marked_comprehension A P clearedD2949 n ρ
  refine ⟨y,hlen,?_⟩
  intro j hj
  rw [hbits j hj]
  unfold clearedD2949
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q]
  rfl

-- Row-to-row actual carry-true update at position i. This is a tape
-- content equality on every actual raw bit, not finite external vectors.
include P in
theorem clearTrueStep2949(x n i a b:A.α)
    (hi:ltP A i n)(hone:(M).bit i x)
    (ha:Cleared2949 A P x n i a)
    (hb:Cleared2949 A P x n (A.succ i) b):
    (M).bit i a∧¬(M).bit i b∧
    ∀j,ltP A j n→j≠i→((M).bit j a↔(M).bit j b):=by
  refine ⟨(ha.2 i hi).mpr ⟨le_refl A C _,hone⟩,?_,?_⟩
  · intro h
    exact lt_not_le A C _ _ (lt_self_succ A C i) ((hb.2 i hi).mp h).1
  · intro j hj hne
    rw [ha.2 j hj,hb.2 j hj]
    constructor
    · rintro ⟨hl,hbit⟩
      have hh:ltP A i j:=((le_lt_or_eq A C _ _).mp hl).resolve_right (Ne.symm hne)
      exact ⟨(succ_le_lt A C _ _).mpr hh,hbit⟩
    · rintro ⟨hl,hbit⟩
      exact ⟨le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C i)) hl,hbit⟩

-- At first zero c<n the raw bits of successor are precisely zero on
-- processed prefix, true at c, and unchanged strictly above c.
include P in
theorem clearFalseFinish2949(x n c a:A.α)
    (hc:ltP A c n)(hpre:lowerOnes2941 A P x c)(hzero:¬(M).bit c x)
    (ha:Cleared2949 A P x n c a):
    ¬(M).bit c a∧(M).bit c (A.succ x)∧
      ∀j,ltP A j n→j≠c→((M).bit j a↔(M).bit j (A.succ x)):=by
  refine ⟨fun h=>hzero ((ha.2 c hc).mp h).2,
    (actualRipple2941 A P c x).mpr (Or.inr ⟨hzero,hpre⟩),?_⟩
  intro j hj hne
  rcases trichotomy A C j c with hlt|he|hgt
  · have hp:lowerOnes2941 A P x j:=fun k hk=>hpre k (lt_trans A C _ _ _ hk hlt)
    have hbit:(M).bit j x:=hpre j hlt
    rw [ha.2 j hj,actualRipple2941 A P j x]
    simp [hp,hbit,lt_not_le A C _ _ hlt]
  · exact False.elim (hne he)
  · have hn:¬lowerOnes2941 A P x j:=fun h=>hzero (h c hgt)
    rw [ha.2 j hj,actualRipple2941 A P j x]
    simp [hn,lt_le A _ _ hgt]

include P in
theorem clearOverflow2949(x n a:A.α)(ha:Cleared2949 A P x n n a):
    ∀j,ltP A j n→¬(M).bit j a:=by
  intro j hj h
  exact lt_not_le A C _ _ hj ((ha.2 j hj).mp h).1

#print axioms prefixOnesExact2949
#print axioms firstZero2949
#print axioms clearedExists2949
#print axioms clearTrueStep2949
#print axioms clearFalseFinish2949
#print axioms clearOverflow2949
end ATG.PAResearch.L2781
