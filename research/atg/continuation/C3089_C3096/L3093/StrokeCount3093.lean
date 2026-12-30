import PrefixSum3093
import GrammarBits3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta)
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "three" => num M 3

def threeTerm3093:PATerm:=.succ (.succ (.succ .zero))
def strokeBitD3093:DFormula:=
  let addr:=.mul threeTerm3093 (.var 1)
  dand (bitD (.var 2) addr) (dand (.neg (bitD (.var 2) (.succ addr))) (.neg (bitD (.var 2) (.succ (.succ addr)))))
def strokeCountD3093:DFormula:=
  dor (dand strokeBitD3093 (.eq (.var 0) (.succ .zero)))
    (dand (.neg strokeBitD3093) (.eq (.var 0) .zero))

def isStroke3093(F i:A.α):Prop:=
  (M).bit (A.mul three i) F∧¬(M).bit (A.succ (A.mul three i)) F∧¬(M).bit (A.succ (A.succ (A.mul three i))) F

include P in
theorem strokeBitExact3093(F i v:A.α):
    feval E (Arithmetic.push v (Arithmetic.push i (fun _=>F))) strokeBitD3093↔isStroke3093 A P F i:=by
  unfold strokeBitD3093 isStroke3093
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval]
  have h3:Arithmetic.teval E (Arithmetic.push v (Arithmetic.push i (fun _=>F))) threeTerm3093=num M 3:=by
    rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
    rfl
  have hp(t:PATerm):feval E (Arithmetic.push v (Arithmetic.push i (fun _=>F))) (.neg (bitD (.var 2) t))↔
      ¬(M).bit (Arithmetic.teval E (Arithmetic.push v (Arithmetic.push i (fun _=>F))) t) F:=by
    change (¬feval E _ (bitD _ _))↔_
    rw [bitD_internal E H Q]
    rfl
  rw [bitD_internal E H Q,hp,hp]
  change ((M).bit (A.mul (Arithmetic.teval E _ threeTerm3093) i) F∧
    ¬(M).bit (A.succ (A.mul (Arithmetic.teval E _ threeTerm3093) i)) F∧
    ¬(M).bit (A.succ (A.succ (A.mul (Arithmetic.teval E _ threeTerm3093) i))) F)↔_
  rw [h3]

include P in
theorem strokeCountExact3093(F i v:A.α):
    feval E (Arithmetic.push v (Arithmetic.push i (fun _=>F))) strokeCountD3093↔
      (isStroke3093 A P F i∧v=oneA A)∨(¬isStroke3093 A P F i∧v=A.zero):=by
  unfold strokeCountD3093
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,strokeBitExact3093 A P]
  have hn:feval E (Arithmetic.push v (Arithmetic.push i (fun _=>F))) (.neg strokeBitD3093)↔¬isStroke3093 A P F i:=not_congr (strokeBitExact3093 A P F i v)
  rw [hn]
  rfl

include P in
theorem strokePrefixExists3093(F N:A.α):
    ∃u v,SumHist3093 A P strokeCountD3093 (fun _=>F) N u v:=by
  apply sum_exists3093 A P
  intro i
  by_cases hs:isStroke3093 A P F i
  · exact ⟨oneA A,(strokeCountExact3093 A P F i _).mpr (Or.inl ⟨hs,rfl⟩)⟩
  · exact ⟨A.zero,(strokeCountExact3093 A P F i _).mpr (Or.inr ⟨hs,rfl⟩)⟩

include P in
theorem strokePrefixStep3093(F N u v i:A.α)(h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hi:ltP A i N):
    beta E u v (A.succ i)=(if isStroke3093 A P F i then A.succ (beta E u v i) else beta E u v i):=by
  classical
  obtain ⟨r,hr,hh⟩:=h.2 i hi
  rcases (strokeCountExact3093 A P F i r).mp hr with ⟨hs,rfl⟩|⟨hs,rfl⟩
  · rw [hh,add_one A C,if_pos hs]
  · rw [hh,(C).add0,if_neg hs]

include P in
theorem rawIsStroke3093(F N t:A.α)(c:Nat)(hc:GlobalRawCode M F N t (nv M c)):
    isStroke3093 A P F t↔c=4:=by
  obtain ⟨_,h0,h1,h2⟩:=rawTokenPhysical3085 A P F N t c hc
  unfold isStroke3093
  rw [h0,h1,h2]
  omega

#print axioms strokeBitExact3093
#print axioms strokeCountExact3093
#print axioms strokePrefixExists3093
#print axioms strokePrefixStep3093
#print axioms rawIsStroke3093
end ATG.PAResearch.L2781
