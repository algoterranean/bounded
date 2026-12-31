import StrokeSyntax3423
import RawVal3331
import GrammarBits3085
namespace ATG.PAResearch.ROOT3423
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem strokeCodeExact3423(F N j:A.α)(c:Nat)(h:GlobalRawCode M F N j (nv M c)):
    RawStroke3423 A P F j↔c=4:=by
  obtain ⟨_,h0,h1,h2⟩:=rawTokenPhysical3085 A P F N j c h
  unfold RawStroke3423
  rw [mul_comm A C j (num M 3)]
  dsimp only
  rw [h0,h1,h2]
  omega

include P in
theorem strokeHasCode3423(F N j:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)(hj:ltP A j N)
    (hs:RawStroke3423 A P F j):
    GlobalRawCode M F N j (nv M 4):=by
  have hj':strict M j (A.add A.zero N):=by rw [zero_add A C];exact (strictPA3085 A P _ _).mpr hj
  obtain ⟨c,hc⟩:=hg.1.2.1 j (zero_le A C _) hj'
  have hc':leP A c (num M 5):=by rw [←numNV3085 A P];exact hc.2.1
  obtain ⟨v,_,hv⟩:=finiteIndex2973 A P c 5 hc'
  have hv':c=nv M v:=hv.trans (numNV3085 A P v).symm
  rw [hv'] at hc
  have he:v=4:=(strokeCodeExact3423 A P F N j v hc).mp hs
  subst v;exact hc

include P in
theorem nameStrokeBlock3423(F N name:A.α)
    (hn:Name3331 (GlobalRawCode M F N) name):
    ∃s,leP A (A.add s (A.succ name)) N∧StrokeBlock A (RawStroke3423 A P F) s (A.succ name):=by
  obtain ⟨b,k,i,pol,hc,hl⟩:=hn
  let s:=A.add b (A.succ i)
  have hs: A.add s (A.succ name)=A.add b (A.add i (A.add name (nv M 2))):=by
    have h2:A.add name (nv M 2)=A.succ (A.succ name):=by
      rw [numNV3085 A P,numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl,(C).addS,(C).addS,(C).add0]
    unfold s
    rw [add_assoc A C,h2]
    simp only [(C).addS,succ_add A C]
  have hend:ltP A (A.add s (A.succ name)) N:=by
    rw [hs]
    exact (strictPA3085 A P _ _).mp hl.2.1.2.1
  refine ⟨s,lt_le A _ _ hend,?_⟩
  intro j hj
  have hA:leP A (M).one (A.succ j):=by
    change leP A (A.succ A.zero) (A.succ j)
    exact (succ_le_lt A C _ _).mpr (succ_pos A C _)
  have hB:leP A (A.succ j) (suc M name):=by
    rw [show suc M name=A.succ name from by change A.add name (oneA A)=A.succ name;exact add_one A C _]
    exact (succ_le_lt A C _ _).mpr hj
  have hstroke:=hl.2.2 (A.succ j) hA hB
  have he:A.add s j=A.add b (A.add i (A.succ j)):=by
    unfold s;rw [add_assoc A C,succ_add A C,(C).addS]
    simp only [(C).addS]
  rw [he]
  exact (strokeCodeExact3423 A P F N _ 4 hstroke.2).mpr rfl

include P in
theorem maxNameLower3423(F N cap mx:A.α)(hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hm:MaxRun A (RawStroke3423 A P F) N mx):leP A (A.succ cap) mx:=by
  obtain ⟨s,he,hb⟩:=nameStrokeBlock3423 A P F N cap hcap.2
  exact hm.2 s (A.succ cap) he hb

#print axioms strokeCodeExact3423
#print axioms strokeHasCode3423
#print axioms nameStrokeBlock3423
#print axioms maxNameLower3423
end ATG.PAResearch.ROOT3423
