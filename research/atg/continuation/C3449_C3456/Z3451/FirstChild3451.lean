import PhysicalConcat3451
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem firstWidthLen3451:
    A.mul (nv M 3) (A.add A.zero (nv M 5))=num M 15:=by
  rw [ATG.PAResearch.L2525.zero_add A C,numNV3085 A P,numNV3085 A P,←numMul2981 A P]

-- No dependence on scratch or query-head location: actual payload bits
-- at a physical row alone determine the literal child Val relation.
include P in
theorem firstChildValFromTape3451(q b n T row mx N F B W cap:A.α)
    (hn:n=A.mul (nv M 3) N)
    (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hb:∀i:Nat,i<15→((M).bit (num M i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14))
    (hOld:∀i,ltP A i n→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))
      (if (M).bit i F then num M 1 else A.zero))
    (hNew:∀i,ltP A i (num M 15)→pairAtI M W (sCellAt M q b n T row (num M 1)
      (A.add (appendBase3447 A mx n) i)) (if (M).bit i B then num M 1 else A.zero)):
    ∃V,QuerySlice3443 A P q b n T row mx (A.add n (num M 15)) W V∧
      @RawHead3331 M V (A.add N (nv M 5))∧
      (∀a,GlobalRawVerifier M V a (A.add N (nv M 5))↔
           GlobalRawVerifier M F a N∧¬(M).bit A.zero a)∧
      (∀U,QuerySlice3443 A P q b n T row mx (A.add n (num M 15)) W U→U=V):=by
  obtain ⟨V,hv,hcat,huniq⟩:=physicalConcatRead3451 A P q b n T row mx n F (num M 15) B W hOld hNew
  have hcat':MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) (A.add A.zero (nv M 5))) F B V:=by
    rw [←hn,firstWidthLen3451 A P];exact hcat
  refine ⟨V,hv,?_,?_,huniq⟩
  · have hh:=concatenatedHead3451 A P F B V N (A.add A.zero (nv M 5)) hcat'
    simpa [ATG.PAResearch.L2525.zero_add A C] using hh
  · intro a
    have hh:=concatenatedUnitVal3451 A P F B V a N A.zero A.zero cap hF hg hcap (Or.inl rfl)
      (zero_le A C cap) (firstClauseRawCode3451 A P B hb) hcat'
    have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
    simpa [ATG.PAResearch.L2525.zero_add A C,hz] using hh

-- At an actual sealed first negative-unit frame.
include P in
theorem firstChildVal3451(q b n T row s ip h0 h1 mx N F c r B out W cap:A.α)
    (hn:n=A.mul (nv M 3) N)
    (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hr:leP A r mx)(hpay:leP A (A.add (appendBase3447 A mx n) (num M 15)) T)
    (hb:∀i:Nat,i<15→((M).bit (num M i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14))
    (hf:AppendFrame A P q b n T row s ip h0 h1 mx n F c r (num M 15) B (oneA A) out W):
    ∃V,QuerySlice3443 A P q b n T row mx (A.add n (num M 15)) W V∧
      @RawHead3331 M V (A.add N (nv M 5))∧
      (∀a,GlobalRawVerifier M V a (A.add N (nv M 5))↔
           GlobalRawVerifier M F a N∧¬(M).bit A.zero a)∧
      (∀U,QuerySlice3443 A P q b n T row mx (A.add n (num M 15)) W U→U=V):=by
  obtain ⟨_,hOld,hNew,_⟩:=appendFullTape3447 A P q b n T row s ip h0 h1 mx n F c r (num M 15) B out W hr hpay hf
  exact firstChildValFromTape3451 A P q b n T row mx N F B W cap hn hF hg hcap hb hOld hNew

#print axioms firstWidthLen3451
#print axioms firstChildValFromTape3451
#print axioms firstChildVal3451
end ATG.PAResearch.Z3451
