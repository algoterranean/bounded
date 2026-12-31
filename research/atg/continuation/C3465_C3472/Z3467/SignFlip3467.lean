import UnitFlip3459
import RebindFrame3455
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.A3377 ATG.PAResearch.A3409 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3443 ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open Arithmetic (feval teval)
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- A literal bit-clear operation on actual marked numeric words. The
-- sign offset is supplied internally and exactly one raw bit is cleared.
def clearBitD3467:DFormula:=
  dand (.neg (.eq (.var 0) (.var 1))) (bitD (.var 2) (.var 0))
include P in
theorem clearBitExact3467(i p U:A.α):
    feval E (Arithmetic.push i (Arithmetic.push p (fun _=>U))) clearBitD3467↔
      i≠p∧(M).bit i U:=by
  unfold clearBitD3467
  rw [Arithmetic.dand_eval,bitD_internal E H Q]
  rfl

include P in
theorem signOffsetPaid3467(v:A.α):ltP A (num M 5) (unitLength3459 A P v):=by
  rw [unitLengthStrokes3459 A P]
  exact lt_le_trans A C _ _ _ (numeralLt A P 5 12 (by decide)) (add_ge_right A C _ _)

-- Negative actual concatenation → positive concatenation by clearing
-- the unique physical sign bit k+5. No unit stroke recopy is necessary.
include P in
theorem actualConcatFlip3467(k F v B0 U0:A.α)
    (h0:UnitWord3459 A P v A.zero B0)
    (hcat:MarkedConcat3443 A P k (unitLength3459 A P v) F B0 U0):
    ∃B1 U1,UnitWord3459 A P v (oneA A) B1∧
      MarkedConcat3443 A P k (unitLength3459 A P v) F B1 U1∧
      (∀i,ltP A i (A.add k (unitLength3459 A P v))→
        ((M).bit i U1↔i≠A.add k (num M 5)∧(M).bit i U0))∧
      (M).bit (A.add k (num M 5)) U0∧¬(M).bit (A.add k (num M 5)) U1:=by
  let a:=unitLength3459 A P v
  let p:=A.add k (num M 5)
  have h5:=signOffsetPaid3467 A P v
  have hP:ltP A p (A.add k a):=add_lt_mono_left A C _ _ _ h5
  obtain ⟨B1,h1⟩:=actualUnitWord3459 A P v (oneA A) (Or.inr rfl)
  obtain ⟨U1,hlen,hb,hm⟩:=actual_marked_comprehension A P clearBitD3467 (A.add k a)
    (Arithmetic.push p (fun _=>U0))
  have hbits(i:A.α)(hi:ltP A i (A.add k a)):((M).bit i U1↔i≠p∧(M).bit i U0):=
    (hb i hi).trans (clearBitExact3467 A P i p U0)
  obtain ⟨hb0,hb1⟩:=unitFlipBitFive3459 A P v B0 B1 h0 h1
  have hcat':MarkedConcat3443 A P k a F B1 U1:=by
    refine ⟨hlen,hm,?_,?_⟩
    · intro i hi
      have hi':ltP A i (A.add k a):=lt_le_trans A C _ _ _ hi (add_ge_left A _ _)
      have hn:i≠p:=fun he=>lt_not_le A C _ _ hi (he ▸ add_ge_left A k (num M 5))
      rw [hbits i hi',hcat.2.2.1 i hi]
      simp [hn]
    · intro i hi
      rw [hbits _ (add_lt_mono_left A C _ _ _ hi),hcat.2.2.2 i hi]
      by_cases he:i=num M 5
      · subst i;simp [p,hb1]
      · have hn:A.add k i≠p:=fun h=>he (add_cancel_left A C _ _ k h)
        have hh:=unitFlipOffBit3459 A P v B0 B1 i h0 h1 hi he
        exact ⟨fun h=>hh.mp h.2,fun h=>⟨hn,hh.mpr h⟩⟩
  exact ⟨B1,U1,h1,hcat',hbits,(hcat.2.2.2 (num M 5) h5).mpr hb0,fun h=>(hbits p hP).mp h |>.1 rfl⟩

-- Physical query trit functions for the actual rebound query after
-- clearing one paid raw bit. Every other physical cell agrees, including
-- consumed metadata, delimiters, and scratch.
include P in
theorem reboundClearBit3467(mx k U0 U1 r f p:A.α)
    (hr:leP A r mx)(hf:ltP A f k)
    (hb:∀i,ltP A i k→((M).bit i U1↔i≠f∧(M).bit i U0)):
    (p=A.add (queryBase3431 A mx) f→ReboundV A P mx k U1 r (num M 1) p=A.zero)∧
    (p≠A.add (queryBase3431 A mx) f→ReboundV A P mx k U1 r (num M 1) p=
      ReboundV A P mx k U0 r (num M 1) p):=by
  constructor
  · intro he;subst p
    unfold ReboundV
    simp only [nOneNe A P,if_false]
    rw [countRawPayload3439 A P mx k U1 A.zero r f hr hf]
    have hn:¬(M).bit f U1:=fun h=>(hb f hf).mp h |>.1 rfl
    simp [hn]
  · intro hp
    have hh:copyHit3431 A P mx k U1 p↔copyHit3431 A P mx k U0 p:=by
      constructor
      · rintro ⟨i,hi,he,hbi⟩
        exact ⟨i,hi,he,(hb i hi).mp hbi |>.2⟩
      · rintro ⟨i,hi,he,hbi⟩
        have hn:i≠f:=fun h=>hp (h ▸ he)
        exact ⟨i,hi,he,(hb i hi).mpr ⟨hn,hbi⟩⟩
    simp [ReboundV,CountV,QV,nOneNe A P,hh]

#print axioms clearBitExact3467
#print axioms signOffsetPaid3467
#print axioms actualConcatFlip3467
#print axioms reboundClearBit3467
end ATG.PAResearch.Z3467
