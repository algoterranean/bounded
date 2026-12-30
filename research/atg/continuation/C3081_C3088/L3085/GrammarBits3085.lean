import ClauseTokens3085
import PaperIActualDecisionSyntax
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "three" => num M 3

include P in
theorem numNV3085(k:Nat):nv M k=num M k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>change A.add (nv M k) (oneA A)=A.add (num M k) (oneA A);rw [ih]

include P in
theorem strictPA3085(a z:A.α):strict M a z↔ltP A a z:=by
  change (leP A a z∧a≠z)↔ltP A a z
  constructor
  · intro h;rcases (le_lt_or_eq A C _ _).mp h.1 with h'|h';exact h';exact False.elim (h.2 h')
  · intro h;exact ⟨lt_le A _ _ h,fun e=>by subst z;exact (lt_not_le A C _ _ h (le_refl A C _))⟩

include P in
theorem codeBitNum3085(c r:Nat):MCodeBit M (num M c) (num M r)↔
    (r=0∧(c=4∨c=5))∨(r=1∧(c=2∨c=3))∨(r=2∧(c=1∨c=3∨c=5)):=by
  unfold MCodeBit
  change ((num M r=num M 0∧(num M c=nv M 4∨num M c=nv M 5))∨
      (num M r=oneA A∧(num M c=nv M 2∨num M c=nv M 3))∨
      (num M r=nv M 2∧(num M c=oneA A∨num M c=nv M 3∨num M c=nv M 5)))↔_
  rw [←show num M 1=oneA A from zero_add A C _]
  simp only [numNV3085 A P,(numInj2981 A P).eq_iff]

-- Exact original raw token predicate entails the three physical
-- input bits and room for all three reads in the fixed native machine.
include P in
theorem rawTokenPhysical3085(F N t:A.α)(c:Nat)(h:GlobalRawCode M F N t (nv M c)):
    ltP A (A.succ (A.succ (A.mul three t))) (A.mul three N)∧
    ((M).bit (A.mul three t) F↔c=4∨c=5)∧
    ((M).bit (A.succ (A.mul three t)) F↔c=2∨c=3)∧
    ((M).bit (A.succ (A.succ (A.mul three t))) F↔c=1∨c=3∨c=5):=by
  obtain ⟨ht,_,hb⟩:=h
  have ht':ltP A t N:=(strictPA3085 A P _ _).mp ht
  have hm:=mul_mono_left A C _ _ three ((succ_le_lt A C _ _).mpr ht')
  rw [(C).mulS] at hm
  have h3:A.add (A.mul three t) three=A.succ (A.succ (A.succ (A.mul three t))):=by
    rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl,(C).addS,(C).addS,(C).addS,(C).add0]
  have hroom:ltP A (A.succ (A.succ (A.mul three t))) (A.mul three N):=(succ_le_lt A C _ _).mp (h3 ▸ hm)
  have hb0:=hb (num M 0) (show (M).le (num M 0) (nv M 2) by rw [numNV3085 A P];exact numMono2965 A P _ _ (by decide))
  have hb1:=hb (num M 1) (show (M).le (num M 1) (nv M 2) by rw [numNV3085 A P];exact numMono2965 A P _ _ (by decide))
  have hb2:=hb (num M 2) (show (M).le (num M 2) (nv M 2) by rw [numNV3085 A P];exact le_refl A C _)
  have hn0:A.add (A.mul three t) (num M 0)=A.mul three t:=(C).add0 _
  have hn1:A.add (A.mul three t) (num M 1)=A.succ (A.mul three t):=by rw [numSucc2973 A P 0,show num M 0=A.zero from rfl,(C).addS,(C).add0]
  have hn2:A.add (A.mul three t) (num M 2)=A.succ (A.succ (A.mul three t)):=by rw [numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl,(C).addS,(C).addS,(C).add0]
  change ((M).bit (A.add (A.mul (nv M 3) t) (num M 0)) F↔_) at hb0
  change ((M).bit (A.add (A.mul (nv M 3) t) (num M 1)) F↔_) at hb1
  change ((M).bit (A.add (A.mul (nv M 3) t) (num M 2)) F↔_) at hb2
  rw [numNV3085 A P,hn0,numNV3085 A P,codeBitNum3085 A P] at hb0
  rw [numNV3085 A P,hn1,numNV3085 A P,codeBitNum3085 A P] at hb1
  rw [numNV3085 A P,hn2,numNV3085 A P,codeBitNum3085 A P] at hb2
  exact ⟨hroom,by simpa using hb0,by simpa using hb1,by simpa using hb2⟩

-- Raw physical address after a token advance.
include P in
theorem tokenAdvance3085(t:A.α):A.mul three (A.succ t)=s3 (A.mul three t):=by
  rw [(C).mulS,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl,(C).addS,(C).addS,(C).addS,(C).add0]
  simp only [scEq3005 A P]

#print axioms strictPA3085
#print axioms codeBitNum3085
#print axioms rawTokenPhysical3085
#print axioms tokenAdvance3085
end ATG.PAResearch.L2781
