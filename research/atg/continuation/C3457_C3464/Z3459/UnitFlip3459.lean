import UnitPattern3459
namespace ATG.PAResearch.Z3459
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.A3377 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "BF" => basic_facts M HV (fun _=>A.zero)

-- A unit token away from sign position has polarity-independent code.
include P in
theorem signedUnitSameOffSign3459(v pol pol' j c:A.α)(hj:j≠num M 1)
    (hu:SignedUnit3331 M v pol j c):SignedUnit3331 M v pol' j c:=by
  rcases hu with h|⟨off,he,hL⟩|h
  · exact Or.inl h
  · apply Or.inr;apply Or.inl;refine ⟨off,he,?_⟩
    rcases hL with ⟨ho,_⟩|h|h
    · change j=A.add (M).one off at he
      rw [ho,show (M).zero=A.zero from rfl,(C).add0,show (M).one=num M 1 from (ATG.PAResearch.L2525.zero_add A C _).symm] at he
      exact False.elim (hj he)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)

-- Exact bitwise effect of changing the negative unit to a positive
-- unit. This covers every internal raw bit (not just finite fixtures).
include P in
theorem unitFlipOffBit3459(v B0 B1 i:A.α)
    (h0:UnitWord3459 A P v A.zero B0)(h1:UnitWord3459 A P v (oneA A) B1)
    (hi:ltP A i (unitLength3459 A P v))(hn:i≠num M 5):
    ((M).bit i B0↔(M).bit i B1):=by
  have h3:ltP A A.zero (nv M 3):=by rw [numNV3085 A P];exact numeralLt A P 0 3 (by decide)
  obtain ⟨j,o,he,ho⟩:=div_exists A C i (nv M 3) h3
  have hj:ltP A j (unitTokens3459 A P v):=by
    by_contra hn'
    have hle:=mul_mono_left A C _ _ (nv M 3) (not_lt_le A C _ _ hn')
    have hge:leP A (A.mul (nv M 3) j) i:=by rw [he];exact add_ge_left A _ _
    exact lt_not_le A C _ _ hi (le_trans A C _ _ _ hle hge)
  have ho':leP A o (nv M 2):=by
    rw [numNV3085 A P] at ho
    rw [numNV3085 A P]
    exact (lt_succ_le A C _ _).mp (by rw [←numSucc2973 A P 2];exact ho)
  by_cases hsign:j=num M 1
  · subst j
    rw [numNV3085 A P] at ho'
    obtain ⟨o',hsmall,rfl⟩:=finiteIndex2973 A P o 2 ho'
    rw [numNV3085 A P,←numMul2981 A P,←numAdd2973 A P] at he
    rw [he]
    have hh0:=unitSignBits3459 A P v A.zero B0 h0 (Or.inl rfl) o' (by omega)
    have hh1:=unitSignBits3459 A P v (oneA A) B1 h1 (Or.inr rfl) o' (by omega)
    interval_cases o'
    · exact ⟨fun h=>False.elim (by have :=hh0.mp h;omega),fun h=>False.elim (by have :=hh1.mp h;omega)⟩
    · exact ⟨fun _=>hh1.mpr (Or.inl rfl),fun _=>hh0.mpr (Or.inl rfl)⟩
    · exact False.elim (hn he)
  · have hu:=signedUnitGrammar3331 BF HV (fun _=>A.zero) v A.zero (Or.inl rfl)
    obtain ⟨c,hc⟩:=hu.1.2.1 j ((BF).B9 _) (by
      have ht:strict M j (unitTokens3459 A P v):=(strictPA3085 A P _ _).mpr hj
      change strict M j (A.add A.zero (unitTokens3459 A P v))
      rw [ATG.PAResearch.L2525.zero_add A C]
      exact ht)
    have hc':=signedUnitSameOffSign3459 A P v A.zero (oneA A) j c hsign hc
    rw [he]
    exact (unitWordCode3459 A P v A.zero B0 j c h0 hc o ho').trans
      (unitWordCode3459 A P v (oneA A) B1 j c h1 hc' o ho').symm

include P in
theorem unitFlipBitFive3459(v B0 B1:A.α)
    (h0:UnitWord3459 A P v A.zero B0)(h1:UnitWord3459 A P v (oneA A) B1):
    (M).bit (num M 5) B0∧¬(M).bit (num M 5) B1:=by
  have hh0:=unitSignBits3459 A P v A.zero B0 h0 (Or.inl rfl) 2 (by decide)
  have hh1:=unitSignBits3459 A P v (oneA A) B1 h1 (Or.inr rfl) 2 (by decide)
  have hz:oneA A≠A.zero:=(C).noZero _
  simpa [hz] using And.intro (hh0.mpr (Or.inr ⟨rfl,rfl⟩)) (fun hh : (M).bit (num M 5) B1=> by
    rcases hh1.mp hh with hf|⟨_,hf⟩
    · omega
    · exact hz hf)

#print axioms signedUnitSameOffSign3459
#print axioms unitFlipOffBit3459
#print axioms unitFlipBitFive3459
end ATG.PAResearch.Z3459
