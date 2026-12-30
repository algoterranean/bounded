import EndpointOwner3125
import ClauseGrammarSteps3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "three" => num M 3
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "τ" => parserTime3093 A P

def PackedFullFrames3125(F N x u v T origin W:A.α):Prop:=
  ∀row p s h,leP A (A.add origin row) T→fullOwnerRel3117 A P p s h row F N x u v→
    RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero

include P in
theorem shiftedTokenEnd3125(F N u v origin t:A.α)(c:Nat)(hc:c=0∨c=1)
    (h:GlobalRawCode M F N t (nv M c))(hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v):
    A.add origin (τ u v (A.succ t))=s3 (A.add origin (τ u v t)):=by
  rw [simpleTokenChrono3093 A P F N u v t c hc h hcount]
  simp only [scEq3005 A P,(C).addS]

include P in
theorem actualOpenRun3125(F N x u v T origin W start L:A.α)(first:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hf:first=true↔start=A.zero)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (hn:leP A (A.mul three N) T)
    (ht:leP A (A.add origin (τ u v (A.succ start))) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    ThreeSteps3077 A P (A.mul three N) T (A.add origin (τ u v start)) W F:=by
  obtain ⟨ep,he,ho,hclose,hcov⟩:=hc.2
  have hraw:GlobalRawCode M F N start (nv M 0):=by
    have h:=ho.2
    change GlobalRawCode M F N (A.add start A.zero) (nv M 0) at h
    rw [(C).add0] at h;exact h
  let m:=if first then 0 else 1
  have hm:m<2:=by cases first <;> decide
  have hτ:τ u v (A.succ start)=A.add (τ u v start) three:=
    (simpleTokenChrono3093 A P F N u v start 0 (Or.inl rfl) hraw hcount).trans (addThree3109 A P _).symm
  obtain ⟨f0,f1,f2⟩:=delimPackedFrames3117 A P F N x u v T origin W start L A.zero m hframe hc
    (by rw [(C).add0,←hτ];exact ht)
    (fun p s h row hph=>Or.inl ⟨first,ho,by rw [(C).add0];exact hf,hph⟩)
  rw [(C).add0] at f0 f1 f2
  have f3:=hframe _ _ _ _ ht (afterOpenOwner3125 A P F N x u v start L hc)
  rw [shiftedTokenEnd3125 A P F N u v origin start 0 (Or.inl rfl) hraw hcount,tokenAdvance3085 A P] at f3
  exact openGrammarStep3085 A P F N start T x _ W m hm hraw hn hrank f0 f1 f2 f3

include P in
theorem actualCloseRun3125(F N x u v T origin W start L ep:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hep:A.succ ep=L)(hclose:RawWindowCode M (GlobalRawCode M F N) start L ep (oneA A))
    (hs:RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (ht:leP A (A.add origin (τ u v (A.add start L))) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    ThreeSteps3077 A P (A.mul three N) T (A.add origin (τ u v (A.add start ep))) W F:=by
  let t:=A.add start ep
  have hraw:GlobalRawCode M F N t (nv M 1):=by
    rw [numNV3085 A P,show num M 1=oneA A from zero_add A C _]
    exact hclose.2
  have hnext:A.add start L=A.succ t:=by rw [←hep,(C).addS]
  have hτ:τ u v (A.succ t)=A.add (τ u v t) three:=
    (simpleTokenChrono3093 A P F N u v t 1 (Or.inr rfl) hraw hcount).trans (addThree3109 A P _).symm
  have hh:true=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x ep:=by
    exact ⟨fun _=>(closeHit3125 A P _ L ep x hc hep hclose).mpr hs,fun _=>rfl⟩
  obtain ⟨f0,f1,f2⟩:=delimPackedFrames3117 A P F N x u v T origin W start L ep (clauseMode3077 true) hframe hc
    (by rw [←hτ,←hnext];exact ht)
    (fun p s h row hph=>Or.inr ⟨true,hclose,hh,hph⟩)
  have f3:=hframe _ _ _ _ ht (afterCloseOwner3125 A P F N x u v start L hg hc)
  rw [hnext,shiftedTokenEnd3125 A P F N u v origin t 1 (Or.inr rfl) hraw hcount,tokenAdvance3085 A P] at f3
  exact closeGrammarStep3085 A P F N t T x _ W true hraw hn h1 hrank f0 f1 f2 f3

#print axioms shiftedTokenEnd3125
#print axioms actualOpenRun3125
#print axioms actualCloseRun3125
end ATG.PAResearch.L2781
