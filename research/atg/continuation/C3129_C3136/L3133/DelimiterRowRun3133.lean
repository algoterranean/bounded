import LiteralRowRun3133
import InitEOF3125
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
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem delimOwnerStep3133(F N x u v T origin W row p s h:A.α)
    (g:delimOwnerRel3117 A P p s h row F N x u v)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hsat:∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (hallroom:leP A (A.add origin (τ u v N)) T)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    Eval M (stepEnvI M q b (A.mul three N) T (A.add origin row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  obtain ⟨start,L,i,r0,hc,hr,hph⟩:=g
  obtain ⟨ht,_,_⟩:=delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hph hr
  have ht':leP A (A.add origin (τ u v (A.succ (A.add start i)))) T:=le_trans A C _ _ _
    (add_mono_left A C _ _ origin (parserTimeMono3109 A P F N u v _ _ hcount ht (le_refl A C _))) hallroom
  rcases hph with ⟨first,ho,hf,hph⟩|⟨sat,hclose,hs,hph⟩
  · have hi:i=A.zero:=clauseOpenUnique3093 A P _ L i hc ho
    subst i
    rw [(C).add0] at hr hf hph ht'
    rw [hr] at hph
    exact phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hph
      (actualOpenRun3125 A P F N x u v T origin W start L first hc hf hcount hframe hn ht' hrank)
  · have hep:A.succ i=L:=clauseCloseUnique3109 A P _ L i hc hclose
    have htrue:sat=true:=hs.mpr ((closeHit3125 A P _ L i x hc hep hclose).mpr (hsat start L hc))
    subst sat
    have he:A.add start L=A.succ (A.add start i):=by rw [←hep,(C).addS]
    rw [←he] at ht'
    rw [hr] at hph
    exact phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hph
      (actualCloseRun3125 A P F N x u v T origin W start L i hg hc hep hclose (hsat start L hc) hcount hframe hn h1 ht' hrank)

#print axioms delimOwnerStep3133
end ATG.PAResearch.L2781
