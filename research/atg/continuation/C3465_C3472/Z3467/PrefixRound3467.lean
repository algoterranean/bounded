import PrefixSem3467
import OutputReadback3463
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3379 ATG.PAResearch.Z3459 ATG.PAResearch.D3428
open ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem prefixSemSilent3467(q b n T row row' W out U F:A.α)
    (h:OutPrefixSem3467 A P q b n T row W out U F)
    (hkeep:∀j,ltP A j out→((M).bit (sOutBit M q b n T row j) W↔(M).bit (sOutBit M q b n T row' j) W)):
    OutPrefixSem3467 A P q b n T row' W out U F:=by
  intro a
  rw [h a]
  apply and_congr Iff.rfl
  constructor
  · intro ha j hj;exact (ha j hj).trans (hkeep j hj)
  · intro ha j hj;exact (ha j hj).trans (hkeep j hj).symm

-- Actual old prefix preserved by every internal live/frozen history
-- interval, not merely by the local finite physical controls.
include P in
theorem prefixSemRetained3467(q b n T start out W d e F U:A.α)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (hEnd:leP A (A.add start d) T)
    (hOut:leP A out T)(hbit:(M).bit (sOutLen M q b n T start out) W)
    (h:OutPrefixSem3467 A P q b n T start W out U F):
    OutPrefixSem3467 A P q b n T (A.add start d) W out U F:=by
  obtain ⟨_,_,_,_,hkeep⟩:=outputPrefixEnd3463 A P q b n T start out W d e F hBody hEnd hOut hbit
  exact prefixSemSilent3467 A P q b n T start (A.add start d) W out U F h hkeep

-- The actual correct source reply on the literal zero-child plus
-- actual physical chosen-bit emission yields the next-query invariant
-- AND existence of a satisfying assignment to that queried formula.
-- Source-record extraction and physical flip traversal supply premises.
include P in
theorem chosenPrefixRound3467(q b n T row row' W out F U N U0 U1 e d q' b' n' t Z:A.α)(ans:Bool)
    (hsolve:∀z,¬NumericBad A P e d z)
    (hprefix:OutPrefixSem3467 A P q b n T row W out U F)
    (hU:@RawHead3331 M U N)(hN:ltP A A.zero N)
    (hparent:NumericSat A P U)
    (hhead0:@RawHead3331 M U0 (A.add N (unitTokens3459 A P out)))
    (hhead1:@RawHead3331 M U1 (A.add N (unitTokens3459 A P out)))
    (hval0:∀a,GlobalRawVerifier M U0 a (A.add N (unitTokens3459 A P out))↔
      GlobalRawVerifier M U a N∧¬(M).bit out a)
    (hval1:∀a,GlobalRawVerifier M U1 a (A.add N (unitTokens3459 A P out))↔
      GlobalRawVerifier M U a N∧(M).bit out a)
    (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M e Z U0) (firstRecord ans))
    (hkeep:∀j,ltP A j out→((M).bit (sOutBit M q b n T row j) W↔(M).bit (sOutBit M q b n T row' j) W))
    (hemit:(M).bit (sOutBit M q b n T row' out) W↔ans=false):
    NumericSat A P (if ans then U0 else U1)∧
      OutPrefixSem3467 A P q b n T row' W (A.succ out) (if ans then U0 else U1) F:=by
  have hparent':∃a,GlobalRawVerifier M U a N:=(numericSatGlobal3459 A P U N hU hN).mp hparent
  have hs:=actualChosenChildSat3459 A P e d U N U0 U1 out q' b' n' t Z ans hsolve hparent' hhead0 hhead1 hval0 hval1 hrec
  have hpos:=unitTokensPositive3459 A P out N
  have hc0(a:A.α):Check A P rawCheckD (rawEnv A U0 a)↔Check A P rawCheckD (rawEnv A U a)∧¬(M).bit out a:=by
    rw [rawCheck_iff_global3339 A P _ _ _ hhead0 hpos,rawCheck_iff_global3339 A P _ _ _ hU hN]
    exact hval0 a
  have hc1(a:A.α):Check A P rawCheckD (rawEnv A U1 a)↔Check A P rawCheckD (rawEnv A U a)∧(M).bit out a:=by
    rw [rawCheck_iff_global3339 A P _ _ _ hhead1 hpos,rawCheck_iff_global3339 A P _ _ _ hU hN]
    exact hval1 a
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  cases ans
  · refine ⟨hs,prefixSemExtend3467 A P q b n T row row' W out U U1 F (oneA A) hprefix ?_ hkeep ?_⟩
    · intro a;simpa using hc1 a
    · simpa using hemit
  · refine ⟨hs,prefixSemExtend3467 A P q b n T row row' W out U U0 F A.zero hprefix ?_ hkeep ?_⟩
    · intro a;simpa [hz] using hc0 a
    · simpa [hz] using hemit

-- Final physical marked payload, read from the original wrapper W,
-- is itself a Val witness for the original raw input at full cap.
include P in
theorem finalPrefixPhysicalVal3467(q b n T row W F N cap U:A.α)
    (hF:@RawHead3331 M F N)(hN:ltP A A.zero N)
    (hmax:MaxName3331 (GlobalRawCode M F N) cap)
    (hprefix:OutPrefixSem3467 A P q b n T row W (A.succ cap) U F)
    (hsat:NumericSat A P U)
    (hshape:sOutputShape M q b n T row W)
    (hLen:leP A (A.succ cap) T)(hhot:(M).bit (sOutLen M q b n T row (A.succ cap)) W):
    ∃v,SearchReadback3428 A P q b n T row W (A.succ cap) v∧
      Check A P rawCheckD (rawEnv A F v):=by
  obtain ⟨p,hpLen,hpMark,hpBits⟩:=readPhysicalPayload A P q b n T row W (A.succ cap)
  have hp:=prefixSemReadback3467 A P q b n T row W (A.succ cap) U F p hprefix hpBits
  obtain ⟨_,v,hvl,hvm,hvb,hval⟩:=finalCompletePayloadVal A P F N cap p U q b n T row W hF hN hmax hp hsat hshape hLen hhot
    (fun j hj=>(hpBits j hj).symm)
  exact ⟨v,⟨hLen,hhot,hvl,hvm,hvb⟩,hval⟩

#print axioms prefixSemSilent3467
#print axioms prefixSemRetained3467
#print axioms chosenPrefixRound3467
#print axioms finalPrefixPhysicalVal3467
end ATG.PAResearch.Z3467
