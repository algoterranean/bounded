import LocalLiteral3141
import LiteralGlobalRun3133
import GrammarLiteral3085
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
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem actualLiteralRun3141(F N x u v T origin W start L i a pol:A.α)(sat pos val:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)
    (hp:pol=(if pos then oneA A else A.zero))(hv:val=true↔(M).bit a x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:∀row p s h,leP A row (τ u v (literalNext3109 A start i a))→
      leP A (A.add origin row) T→fullOwnerRel3117 A P p s h row F N x u v→
        RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero)
    (hroom:leP A (A.add origin (τ u v (literalNext3109 A start i a))) T)
    (hn:leP A (A.mul three N) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    let row:=A.add origin (τ u v (A.add start i))
    let n:=A.mul three N
    ThreeSteps3077 A P n T row W F∧
    (∀k,ltP A k (A.succ a)→ThreeSteps3077 A P n T (A.add (s3 row) (A.mul three k)) W F)∧
    ThreeSteps3077 A P n T (A.add (s3 row) (A.mul three (A.succ a))) W F∧
    (∀k,leP A k a→Eval M (stepEnvI M q b n T (A.add (s3 (A.add (s3 row) (A.mul three (A.succ a)))) k) A.zero)
      (stringsI M codeW W F) (dynStep .decision (free 4) 0)):=by
  have f:=literalPacked3141 A P F N x u v T origin W start L i a pol sat pos val hc hl hs hp hv hcount hframe hroom
  have hl':RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a (if pos then (M).one else (M).zero):=hp ▸ hl
  obtain ⟨hsr,hs0,hs1,hs2,hstr,her,he0,he1,he2⟩:=literalSpelling3085 A P F N start L i a pos hl'
  exact literalDynamics3085 A P (A.mul three N) T x _ _ a W F sat pos val hn (rawNameBound3133 A P F N start L i a pol hl)
    hsr hs0 hs1 hs2 hstr her he0 he1 he2 hv.symm hrank f

#print axioms actualLiteralRun3141
end ATG.PAResearch.L2781
