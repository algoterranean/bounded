import DelimiterRowRun3133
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

-- Single represented assignment, all clauses satisfied. Every actual
-- parser row from start to EOF accept (exclusive of accepting row)
-- satisfies the original dynamic transition in the same packed word.
include P in
theorem satisfiedTrial3133(F N x u v T origin W:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hsat:∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (ht:leP A (A.add origin (A.succ (τ u v N))) T)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    (∀row,ltP A row (A.succ (τ u v N))→Eval M (stepEnvI M q b (A.mul three N) T (A.add origin row) A.zero)
      (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
    RowFrame3021 A P q b (A.mul three N) T x W (A.add origin (A.succ (τ u v N))) (A.succ (A.mul three N)) (num M 66) A.zero A.zero:=by
  classical
  let first:Bool:=decide (N=A.zero)
  have hf:first=true↔N=A.zero:=by simp [first]
  have hroom:leP A (A.add origin (τ u v N)) T:=le_trans A C _ _ _ (add_mono_left A C _ _ origin (lt_le A _ _ (lt_self_succ A C _))) ht
  refine ⟨?_,hframe _ _ _ _ ht (Or.inr (Or.inr ⟨_,rfl,first,true,hf,rfl,rfl,rfl,rfl⟩))⟩
  intro row hr
  obtain ⟨p,s,h,g⟩:=fullCoverage3133 A P F N x u v row hg hc (lt_le A _ _ hr)
  rcases g with g|g|g
  · exact literalOwnerStep3133 A P F N x u v T origin W row p s h g hc hframe hroom hn hrank
  · exact delimOwnerStep3133 A P F N x u v T origin W row p s h g hg hsat hc hframe hroom hn h1 hrank
  · obtain ⟨r0,he,first',final,hf',hrow,_,_,_⟩:=g
    rw [he] at hrow
    cases final
    · rw [hrow]
      exact eofRun3125 A P F N x u v T origin W first hf hframe ht hn hrank
    · have he':row=A.succ (τ u v N):=hrow
      exact False.elim (ATG.PAResearch.L2525.lt_irrefl A C _ (he' ▸ hr))

#print axioms satisfiedTrial3133
end ATG.PAResearch.L2781
