import SourceReply3459
namespace ATG.PAResearch.Z3459
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual zero-probe source record, ordinary globally correct source
-- e,d and an existing parent witness imply the chosen bit has a witness.
-- A negative reply forces bit v true for *every* parent witness.
include P in
theorem actualZeroProbeChoice3459(e d F N U v q b n t Z:A.α)(ans:Bool)
    (hsolve:∀z,¬NumericBad A P e d z)
    (hparent:∃a,GlobalRawVerifier M F a N)
    (hhead:@RawHead3331 M U (A.add N (unitTokens3459 A P v)))
    (hval:∀a,GlobalRawVerifier M U a (A.add N (unitTokens3459 A P v))↔
      GlobalRawVerifier M F a N∧¬(M).bit v a)
    (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z U) (firstRecord ans)):
    ∃a,GlobalRawVerifier M F a N∧((M).bit v a↔ans=false):=by
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  have hval':∀a,GlobalRawVerifier M U a (A.add N (unitTokens3459 A P v))↔
      GlobalRawVerifier M F a N∧((M).bit v a↔A.zero=oneA A):=by
    intro a;simpa [hz] using hval a
  have hs:=sourceUnitReply3459 A P e d F N U v A.zero q b n t Z ans hsolve hhead hval' hrec
  cases ans
  · obtain ⟨a,ha⟩:=hparent
    have hb:(M).bit v a:=by
      by_contra hn
      exact hs a ha ⟨fun h=>False.elim (hn h),fun h=>False.elim (hz h)⟩
    exact ⟨a,ha,fun _=>rfl,fun _=>hb⟩
  · obtain ⟨a,ha,hb⟩:=hs
    exact ⟨a,ha,fun h=>False.elim (hz (hb.mp h)),fun h=>False.elim (Bool.noConfusion h)⟩

-- At a later round, a physical positive-unit flip or a retained
-- negative child with exact verifier relation has a genuine witness.
-- The single-bit physical mutation itself remains a separate step.
include P in
theorem actualChosenChildSat3459(e d F N U0 U1 v q b n t Z:A.α)(ans:Bool)
    (hsolve:∀z,¬NumericBad A P e d z)
    (hparent:∃a,GlobalRawVerifier M F a N)
    (hhead0:@RawHead3331 M U0 (A.add N (unitTokens3459 A P v)))
    (hhead1:@RawHead3331 M U1 (A.add N (unitTokens3459 A P v)))
    (hval0:∀a,GlobalRawVerifier M U0 a (A.add N (unitTokens3459 A P v))↔
      GlobalRawVerifier M F a N∧¬(M).bit v a)
    (hval1:∀a,GlobalRawVerifier M U1 a (A.add N (unitTokens3459 A P v))↔
      GlobalRawVerifier M F a N∧(M).bit v a)
    (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z U0) (firstRecord ans)):
    NumericSat A P (if ans then U0 else U1):=by
  obtain ⟨a,ha,hb⟩:=actualZeroProbeChoice3459 A P e d F N U0 v q b n t Z ans hsolve hparent hhead0 hval0 hrec
  cases ans
  · exact (numericSatGlobal3459 A P U1 _ hhead1 (unitTokensPositive3459 A P v N)).mpr
      ⟨a,(hval1 a).mpr ⟨ha,hb.mpr rfl⟩⟩
  · exact (numericSatGlobal3459 A P U0 _ hhead0 (unitTokensPositive3459 A P v N)).mpr
      ⟨a,(hval0 a).mpr ⟨ha,fun hn=>Bool.noConfusion (hb.mp hn)⟩⟩

#print axioms actualZeroProbeChoice3459
#print axioms actualChosenChildSat3459
end ATG.PAResearch.Z3459
