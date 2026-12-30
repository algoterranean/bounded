import LiteralPacked3133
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

-- The actual raw spelling itself supplies the name bound a<3N,
-- not an externally imposed maximum or witness certificate.
include P in
theorem rawNameBound3133(F N start L i a pol:A.α)
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    ltP A a (A.mul three N):=by
  have he:=rawLiteralEnd3093 A P _ _ _ _ hl
  have hj:ltP A (A.add start (literalEnd3093 A i a)) N:=(strictPA3085 A P _ _).mp he.2.1
  have hle:leP A a (A.add start (literalEnd3093 A i a)):=by
    unfold literalEnd3093
    exact le_trans A C _ _ _ (le_trans A C _ _ _ (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))) (add_ge_right A C _ _)) (add_ge_right A C _ _)
  have hN:leP A N (A.mul three N):=by
    have h:=mul_mono_left A C _ _ N (numMono2965 A P 1 3 (by decide))
    rw [show num M 1=A.succ A.zero from numSucc2973 A P 0,mul_one A C,mul_comm A C] at h
    exact h
  exact lt_le_trans A C _ _ _ (le_lt_trans A C _ _ _ hle hj) hN

include P in
theorem actualLiteralRun3133(F N x u v T origin W start L i a pol:A.α)(sat pos val:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)
    (hp:pol=(if pos then oneA A else A.zero))(hv:val=true↔(M).bit a x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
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
  have f:=literalPacked3133 A P F N x u v T origin W start L i a pol sat pos val hc hl hs hp hv hcount hframe hroom
  have hl':RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a (if pos then (M).one else (M).zero):=hp ▸ hl
  obtain ⟨hsr,hs0,hs1,hs2,hstr,her,he0,he1,he2⟩:=literalSpelling3085 A P F N start L i a pos hl'
  exact literalDynamics3085 A P (A.mul three N) T x _ _ a W F sat pos val hn (rawNameBound3133 A P F N start L i a pol hl)
    hsr hs0 hs1 hs2 hstr her he0 he1 he2 hv.symm hrank f

#print axioms rawNameBound3133
#print axioms actualLiteralRun3133
end ATG.PAResearch.L2781
