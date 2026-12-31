import UnitWord3459
namespace ATG.PAResearch.Z3459
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.A3377 ATG.PAResearch.A3417 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "nv" => ATGPaperIIIV0Arith.nv
def tokBit3459(c i:Nat):Prop:=
  (i=0∧(c=4∨c=5))∨(i=1∧(c=2∨c=3))∨(i=2∧(c=1∨c=3∨c=5))

-- Exact low-level bit of a genuine internal token with fixed standard
-- code and offset, but potentially nonstandard token index j.
include P in
theorem unitTokenBit3459(v pol B j:A.α)(h:UnitWord3459 A P v pol B)
    (c o:Nat)(ho:o<3)(ht:SignedUnit3331 M v pol j (num M c)):
    ((M).bit (A.add (A.mul (num M 3) j) (num M o)) B↔tokBit3459 c o):=by
  have hh:=unitWordCode3459 A P v pol B j (num M c) h ht (num M o)
    (by rw [numNV3085 A P];exact numMono2965 A P o 2 (by omega))
  change ((M).bit (A.add (A.mul (nv M 3) j) (num M o)) B↔MCodeBit M (num M c) (num M o)) at hh
  rw [numNV3085 A P] at hh
  apply hh.trans
  unfold MCodeBit tokBit3459
  rw [show (M).zero=num M 0 from rfl,show (M).one=num M 1 from (zero_add A C _).symm]
  simp only [numNV3085 A P,(numInj2981 A P).eq_iff]

include P in
theorem unitLengthStrokes3459(v:A.α):
    unitLength3459 A P v=A.add (A.mul (num M 3) (A.succ v)) (num M 12):=by
  unfold unitLength3459 unitTokens3459
  rw [numNV3085 A P,numNV3085 A P,mul_add A C]
  rw [(C).mulS,←numMul2981 A P,add_assoc A C,←numAdd2973 A P]

include P in
theorem unitOpenBits3459(v pol B:A.α)(h:UnitWord3459 A P v pol B)(i:Nat)(hi:i<3):
    ¬(M).bit (num M i) B:=by
  have hh:=unitTokenBit3459 A P v pol B A.zero h 0 i hi (Or.inl ⟨rfl,rfl⟩)
  rw [(C).mul0,zero_add A C] at hh
  exact fun hb=>by have :=hh.mp hb;unfold tokBit3459 at this;omega

include P in
theorem unitSignBits3459(v pol B:A.α)(h:UnitWord3459 A P v pol B)
    (hp:pol=A.zero∨pol=oneA A)(i:Nat)(hi:i<3):
    ((M).bit (num M (3+i)) B↔i=1∨(i=2∧pol=A.zero)):=by
  rcases hp with rfl|rfl
  · have ht:SignedUnit3331 M v A.zero (num M 1) (num M 3):=by
      apply Or.inr;apply Or.inl;refine ⟨A.zero,?_,?_⟩
      · change num M 1=A.add (M).one A.zero
        rw [(C).add0];exact zero_add A C _
      · unfold MLitAt;exact Or.inl ⟨rfl,Or.inr ⟨rfl,(numNV3085 A P 3).symm⟩⟩
    have hh:=unitTokenBit3459 A P v A.zero B (num M 1) h 3 i hi ht
    rw [←numMul2981 A P,←numAdd2973 A P] at hh
    simpa [tokBit3459] using hh
  · have ht:SignedUnit3331 M v (oneA A) (num M 1) (num M 2):=by
      apply Or.inr;apply Or.inl;refine ⟨A.zero,?_,?_⟩
      · change num M 1=A.add (M).one A.zero
        rw [(C).add0];exact zero_add A C _
      · unfold MLitAt;exact Or.inl ⟨rfl,Or.inl ⟨rfl,(numNV3085 A P 2).symm⟩⟩
    have hh:=unitTokenBit3459 A P v (oneA A) B (num M 1) h 2 i hi ht
    rw [←numMul2981 A P,←numAdd2973 A P] at hh
    have hz:oneA A≠A.zero:=(C).noZero A.zero
    simpa [tokBit3459,hz] using hh

-- Physical 000 then signed 010/011 opening six bits.
include P in
theorem unitOpening3459(v pol B:A.α)(h:UnitWord3459 A P v pol B)
    (hp:pol=A.zero∨pol=oneA A)(i:Nat)(hi:i<6):
    ((M).bit (num M i) B↔i=4∨(i=5∧pol=A.zero)):=by
  interval_cases i
  · have hh:=unitOpenBits3459 A P v pol B h 0 (by decide);simp [hh]
  · have hh:=unitOpenBits3459 A P v pol B h 1 (by decide);simp [hh]
  · have hh:=unitOpenBits3459 A P v pol B h 2 (by decide);simp [hh]
  · simpa using unitSignBits3459 A P v pol B h hp 0 (by decide)
  · simpa using unitSignBits3459 A P v pol B h hp 1 (by decide)
  · simpa using unitSignBits3459 A P v pol B h hp 2 (by decide)

-- A stroke at physical 6+3j, with j < v+1, is *exactly* 100.
include P in
theorem unitStroke3459(v pol B j:A.α)(h:UnitWord3459 A P v pol B)
    (hj:ltP A j (A.succ v))(o:Nat)(ho:o<3):
    ((M).bit (A.add (num M 6) (A.add (A.mul (num M 3) j) (num M o))) B↔o=0):=by
  have ht:SignedUnit3331 M v pol (A.add (num M 2) j) (num M 4):=by
    apply Or.inr;apply Or.inl
    refine ⟨A.succ j,?_,?_⟩
    · change A.add (num M 2) j=A.add (M).one (A.succ j)
      rw [(C).addS,←succ_add A C,show A.succ (M).one=num M 2 from by
        rw [numSucc2973 A P];congr 1;exact (zero_add A C _).symm]
    · unfold MLitAt
      apply Or.inr;apply Or.inl
      refine ⟨?_,?_,(numNV3085 A P 4).symm⟩
      · change leP A (oneA A) (A.succ j)
        exact ⟨j,by change A.add (A.succ A.zero) j=A.succ j;rw [succ_add A C,zero_add A C]⟩
      · change leP A (A.succ j) (A.add v (oneA A))
        rw [←succ_add_one A C]
        exact succMono A P _ _ ((lt_succ_le A C _ _).mp hj)
  have hh:=unitTokenBit3459 A P v pol B (A.add (num M 2) j) h 4 o ho ht
  rw [mul_add A C,←numMul2981 A P,add_assoc A C] at hh
  simpa [tokBit3459] using hh

-- Terminal 5 and close 1 give the six physical bits 101001
-- beginning exactly at 6+3*(v+1), independent of polarity.
include P in
theorem unitTermBits3459(v pol B:A.α)(h:UnitWord3459 A P v pol B)(o:Nat)(ho:o<3):
    ((M).bit (A.add (num M 6) (A.add (A.mul (num M 3) (A.succ v)) (num M o))) B↔o=0∨o=2):=by
  have ht:SignedUnit3331 M v pol (A.add (num M 2) (A.succ v)) (num M 5):=by
    apply Or.inr;apply Or.inl
    refine ⟨A.add v (nv M 2),?_,?_⟩
    · change A.add (num M 2) (A.succ v)=A.add (M).one (A.add v (nv M 2))
      rw [numNV3085 A P,add_comm A C v (num M 2),←add_assoc A C]
      rw [show (M).one=num M 1 from (zero_add A C _).symm,←numAdd2973 A P]
      rw [(C).addS,←succ_add A C,←numSucc2973 A P]
    · exact Or.inr (Or.inr ⟨rfl,(numNV3085 A P 5).symm⟩)
  have hh:=unitTokenBit3459 A P v pol B (A.add (num M 2) (A.succ v)) h 5 o ho ht
  rw [mul_add A C,←numMul2981 A P,add_assoc A C] at hh
  simpa [tokBit3459] using hh

include P in
theorem unitCloseBits3459(v pol B:A.α)(h:UnitWord3459 A P v pol B)(o:Nat)(ho:o<3):
    ((M).bit (A.add (num M 6) (A.add (A.mul (num M 3) (A.succ v)) (num M (3+o)))) B↔o=2):=by
  have ht:SignedUnit3331 M v pol (A.add (num M 3) (A.succ v)) (num M 1):=by
    apply Or.inr;apply Or.inr
    refine ⟨?_,zero_add A C _⟩
    change A.add (num M 3) (A.succ v)=A.add v (nv M 4)
    rw [numNV3085 A P,(C).addS,←succ_add A C,←numSucc2973 A P,add_comm A C]
  have hh:=unitTokenBit3459 A P v pol B (A.add (num M 3) (A.succ v)) h 1 o ho ht
  rw [mul_add A C,←numMul2981 A P,add_assoc A C] at hh
  let x:=A.mul (num M 3) (A.succ v)
  have he:A.add (num M 6) (A.add x (num M (3+o)))=A.add (num M 9) (A.add x (num M o)):=by
    rw [numAdd2973 A P 3 o,←add_assoc A C x (num M 3) (num M o),
      add_comm A C x (num M 3),add_assoc A C (num M 3) x (num M o),
      ←add_assoc A C (num M 6) (num M 3) (A.add x (num M o)),←numAdd2973 A P]
  change ((M).bit (A.add (num M 6) (A.add x (num M (3+o)))) B↔o=2)
  rw [he]
  simpa [tokBit3459,x] using hh

#print axioms unitTokenBit3459
#print axioms unitLengthStrokes3459
#print axioms unitOpenBits3459
#print axioms unitSignBits3459
#print axioms unitOpening3459
#print axioms unitStroke3459
#print axioms unitTermBits3459
#print axioms unitCloseBits3459
end ATG.PAResearch.Z3459
