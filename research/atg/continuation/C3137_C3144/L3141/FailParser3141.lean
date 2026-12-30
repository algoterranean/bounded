import ActiveLiteralRun3141
import ActiveDelimRun3141
import FullCoverage3133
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

-- Every actual parser step before the least failing clause's closing
-- boundary in the *spliced* word, not the original unreachable suffix.
include P in
theorem failedParser3141(F N x u v T origin W bad B ep:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)(hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hno:∀j,ltP A j bad→¬failedClauseRel3125 A P j F N x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:ActiveFrames3141 A P F N x u v T origin W bad B)
    (ht:leP A (A.add origin (τ u v (A.add bad B))) T)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (hfailed:ThreeSteps3077 A P (A.mul three N) T (A.add origin (τ u v (A.add bad ep))) W F):
    ∀row,ltP A row (τ u v (A.add bad B))→Eval M (stepEnvI M q b (A.mul three N) T (A.add origin row) A.zero)
      (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  intro row hr
  have hN:=clauseEndBound3141 A P F N bad B hb
  have hEOF:leP A (τ u v (A.add bad B)) (τ u v N):=parserTimeMono3109 A P F N u v _ _ hcount hN (le_refl A C _)
  have hrEOF:ltP A row (τ u v N):=lt_le_trans A C _ _ _ hr hEOF
  obtain ⟨p,s,h,g⟩:=fullCoverage3133 A P F N x u v row hg hcount
    (le_trans A C _ _ _ (lt_le A _ _ hrEOF) (lt_le A _ _ (lt_self_succ A C _)))
  rcases g with g|g|g
  · exact activeLiteralStep3141 A P F N x u v T origin W row p s h bad B ep g hcount hb hep hclose hr hframe ht hn hrank
  · exact activeDelimStep3141 A P F N x u v T origin W row p s h bad B ep g hg hb hep hclose hno hcount hr hframe ht hn h1 hrank hfailed
  · exact False.elim (lt_not_le A C _ _ hrEOF (eofBound3117 A P _ _ _ _ _ _ _ g))

include P in
theorem spliceActiveFrames3141(F N x u v T origin W0 W bad B:A.α)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W0)
    (hpre:∀row y h s p cursor,leP A row T→ltP A row (A.add origin (τ u v (A.add bad B)))→
      RowFrame3021 A P q b (A.mul three N) T y W0 row h s p cursor→RowFrame3021 A P q b (A.mul three N) T y W row h s p cursor):
    ActiveFrames3141 A P F N x u v T origin W bad B:=by
  intro row p s h hlt ht ho
  exact hpre _ _ _ _ _ _ ht (add_lt_mono_left A C _ _ origin hlt) (hframe _ _ _ _ ht ho)

#print axioms failedParser3141
#print axioms spliceActiveFrames3141
end ATG.PAResearch.L2781
