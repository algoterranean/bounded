import ReturnStep3444
import RebindFrame3455
import PrefixRound3467
namespace ATG.PAResearch.Z3475
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- On actual source YES rewind ordinal at the left query marker, the
-- historical row emits a false bit and returns to actual state13 on
-- the same physical rebound query, no change in data.
include P in
theorem actualYesRebound3475(q0 b0 E0 R0 n T i e W F mx k U r out:A.α)
    (hsrc:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision))
    (hBits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e)
    (hR:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W)
    (hBody:Eval M (stepEnvI M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hr:leP A r mx)(hout:leP A out T)
    (hf:ReboundFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
      (A.add (num M 67) (rewindOrdinal3436 A P q0 0)) (A.succ n) (A.succ mx) mx k U r out W):
    let q:=wrapQ A P q0
    let b:=(M).length (A.succ q)
    ReboundFrame A P q b n T (A.succ i) (num M 13) (A.succ n) (A.succ mx) mx k U r (A.succ out) W∧
    leP A (A.succ out) T∧¬(M).bit (sOutBit M q b n T (A.succ i) out) W∧
      ∀j,ltP A j out→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (A.succ i) j) W):=by
  let q:=wrapQ A P q0
  let b:=(M).length (A.succ q)
  let H:=CountH A A.zero (A.succ mx)
  let V:=ReboundV A P mx k U r
  have hW:V (num M 0) (H (num M 0))=num M 0:=by simp [V,ReboundV,show num M 0=A.zero by rfl]
  have hV:V (num M 1) (H (num M 1))=num M 2:=by
    simpa [H,V,CountH,ReboundV,nOneNe A P] using countDelimiter3439 A P mx k U A.zero r hr
  have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact L2525.le_refl A C _
  have hi:inputSymbolI M n (A.succ n) (num M 3) F:=Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)
  have hh:=actualRewindReturn3444 A P q0 b0 E0 R0 n T i e W F (A.succ n) out 0 3 0 H V
    hsrc hBits hR hBody ht (by decide) (by decide) (by decide) hf.1 hip hi hW hV hout hf.2
  simp only [if_pos rfl,scEq3005 A P] at hh
  exact ⟨⟨hh.1,hh.2.1.2.1⟩,hh.2.1.1,hh.2.1.2.2,hh.2.2⟩

-- A YES source record on the literal negative child and an actual
-- physical false-bit emission establish witness-preserving prefix
-- update. This does not require constructing a positive alternative.
include P in
theorem yesPrefixChoice3475(q b n T row row' W out F U N U0 src d q' b' n' t Z:A.α)
    (hsolve:∀z,¬NumericBad A P src d z)
    (hprefix:OutPrefixSem3467 A P q b n T row W out U F)
    (hU:@RawHead3331 M U N)(hN:ltP A A.zero N)
    (hhead0:@RawHead3331 M U0 (A.add N (unitTokens3459 A P out)))
    (hval0:∀a,GlobalRawVerifier M U0 a (A.add N (unitTokens3459 A P out))↔GlobalRawVerifier M U a N∧¬(M).bit out a)
    (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M src Z U0) (firstRecord true))
    (hkeep:∀j,ltP A j out→((M).bit (sOutBit M q b n T row j) W↔(M).bit (sOutBit M q b n T row' j) W))
    (hbit:¬(M).bit (sOutBit M q b n T row' out) W):
    NumericSat A P U0∧OutPrefixSem3467 A P q b n T row' W (A.succ out) U0 F:=by
  have hsat:NumericSat A P U0:=sourceRecordCorrect3459 A P src d U0 _ q' b' n' t Z true hsolve hhead0 hrec
  have hpos:=unitTokensPositive3459 A P out N
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  refine ⟨hsat,prefixSemExtend3467 A P q b n T row row' W out U U0 F A.zero hprefix ?_ hkeep ?_⟩
  · intro a
    rw [rawCheck_iff_global3339 A P _ _ _ hhead0 hpos,rawCheck_iff_global3339 A P _ _ _ hU hN]
    simpa [hz] using hval0 a
  · simp [hz,hbit]

#print axioms actualYesRebound3475
#print axioms yesPrefixChoice3475
end ATG.PAResearch.Z3475
