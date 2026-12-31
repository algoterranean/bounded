import TokenConcat3451
import ClauseWord3447
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.A3409 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.ROOT3447
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "BF" => basic_facts M HV (fun _=>A.zero)
def firstToken3451(t:Nat):Nat:=[0,3,4,5,1].getD t 0

-- Exact classification of a negative unit on variable 0 over any model.
include P in
theorem firstUnitClass3451(j c:A.α)(h:SignedUnit3331 M A.zero A.zero j c):
    ∃t:Nat,t<5∧j=num M t∧c=num M (firstToken3451 t):=by
  have h1:(M).one=num M 1:=(ATG.PAResearch.L2525.zero_add A C _).symm
  have hz:(M).zero=A.zero:=rfl
  rcases h with ⟨hJ,hC⟩|⟨off,hJ,hL⟩|⟨hJ,hC⟩
  · exact ⟨0,by decide,hJ,hC⟩
  · rcases hL with ⟨hO,(⟨hpol,_⟩|⟨_,hc⟩)⟩|⟨hl,hu,hc⟩|⟨ho,hc⟩
    · exact False.elim (nOneNe A P (h1 ▸ hpol).symm)
    · refine ⟨1,by decide,?_,?_⟩
      · change j=A.add (M).one off at hJ
        rw [hO,hz,(C).add0,h1] at hJ
        exact hJ
      · rw [numNV3085 A P] at hc
        exact hc
    · have he:off=(M).one:=le_antisymm A C _ _ (by
        change leP A off (A.add A.zero (M).one) at hu
        rwa [ATG.PAResearch.L2525.zero_add A C] at hu) hl
      refine ⟨2,by decide,?_,?_⟩
      · rw [he,h1] at hJ
        change j=A.add (num M 1) (num M 1) at hJ
        rw [←numAdd2973 A P] at hJ
        exact hJ
      · rw [numNV3085 A P] at hc
        exact hc
    · refine ⟨3,by decide,?_,?_⟩
      · change off=A.add A.zero (nv M 2) at ho
        rw [ATG.PAResearch.L2525.zero_add A C,numNV3085 A P] at ho
        rw [ho,h1] at hJ
        change j=A.add (num M 1) (num M 2) at hJ
        rw [←numAdd2973 A P] at hJ
        exact hJ
      · rw [numNV3085 A P] at hc
        exact hc
  · refine ⟨4,by decide,?_,?_⟩
    · change j=A.add A.zero (nv M 4) at hJ
      rwa [ATG.PAResearch.L2525.zero_add A C,numNV3085 A P] at hJ
    · exact hC.trans h1

include P in
theorem firstClauseRawCode3451(B:A.α)
    (hBits:∀i:Nat,i<15→((M).bit (num M i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14)):
    ∀j c,SignedUnit3331 M A.zero A.zero j c→RawCodeI M B j c:=by
  intro j c h
  obtain ⟨t,ht,rfl,rfl⟩:=firstUnitClass3451 A P j c h
  intro off ho
  have ho':leP A off (num M 2):=by simpa [numNV3085 A P] using ho
  obtain ⟨o,hoN,rfl⟩:=finiteIndex2973 A P off 2 ho'
  change ((M).bit (A.add (A.mul (nv M 3) (num M t)) (num M o)) B↔
    MCodeBit M (num M (firstToken3451 t)) (num M o))
  rw [numNV3085 A P,←numMul2981 A P,←numAdd2973 A P,hBits _ (by omega)]
  unfold MCodeBit
  rw [show (M).zero=num M 0 from rfl,show (M).one=num M 1 from (ATG.PAResearch.L2525.zero_add A C _).symm]
  simp only [numNV3085 A P,(numInj2981 A P).eq_iff]
  interval_cases t <;> interval_cases o <;> decide

-- Actual fixed first-clause physical bit block exists with exact raw code.
include P in
theorem actualFirstClauseCode3451:
    ∃B,(M).length B=A.succ (num M 15)∧(M).bit (num M 15) B∧
      (∀i:Nat,i<15→((M).bit (num M i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14))∧
      (∀j c,SignedUnit3331 M A.zero A.zero j c→RawCodeI M B j c):=by
  obtain ⟨B,hl,hm,hb⟩:=firstClauseWord3447 A P
  exact ⟨B,hl,hm,hb,firstClauseRawCode3451 A P B hb⟩

#print axioms firstUnitClass3451
#print axioms firstClauseRawCode3451
#print axioms actualFirstClauseCode3451
end ATG.PAResearch.Z3451
