import FullReturn3479
import PrefixRound3467
namespace ATG.PAResearch.Z3483
open ATG.PAResearch.ROOT3479 ATG.PAResearch.Z3475 ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.Z3379 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual source NO record on zero-probe U0, with the ordinary
-- correct source and a satisfying parent query U. Starting at
-- the actual state24 left marker, the wrapper finds and mutates the sign bit,
-- performs entire reverse sweep, emits 1 and returns state13. New
-- consumed metadata and output length both equal succ v.
include P in
theorem actualNoGreedy3483(ρ:A.Env)(q b n T start e W F mx K U U0 B0 N v cap src d q' b' n' t Z:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hv:leP A v cap)(hmx:mx=A.succ cap)(hout:leP A v T)
    (hEnd:leP A (fullReturnTime3479 A P start K v) T)
    (hK:K=A.mul (nv M 3) N)(hU:@RawHead3331 M U N)(hN:ltP A A.zero N)
    (hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
    (hB0:UnitWord3459 A P v A.zero B0)
    (hcat:MarkedConcat3443 A P K (unitLength3459 A P v) U B0 U0)
    (hpay:leP A (A.add (appendBase3447 A mx K) (unitLength3459 A P v)) T)
    (hframe:ClearFrame A P q b n T start (num M 24) (A.succ n) (A.succ mx)
      mx K U (A.succ v) (unitLength3459 A P v) B0 v W)
    (hsolve:∀z,¬NumericBad A P src d z)
    (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M src Z U0) (firstRecord false))
    (hprefix:OutPrefixSem3467 A P q b n T start W v U F)
    (hsat:NumericSat A P U):
    let row:=fullReturnTime3479 A P start K v
    let K':=A.add K (unitLength3459 A P v)
    let N':=A.add N (unitTokens3459 A P v)
    ∃U1,ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K' U1 (A.succ v) (A.succ v) W∧
      @RawHead3331 M U1 N'∧GlobalRawGrammar M (GlobalRawCode M U1 N') N'∧MaxName3331 (GlobalRawCode M U1 N') cap∧
      NumericSat A P U1∧OutPrefixSem3467 A P q b n T row W (A.succ v) U1 F:=by
  have hr:leP A (A.succ v) mx:=by rw [hmx];exact ATG.PAResearch.A3417.succMono A P _ _ hv
  obtain ⟨B1,U1,hB1,hcat1,hnext,hhead1,hg1,hcap1,hval1,hbound,hbit,hkeep⟩:=
    fullReturnedChild3479 A P ρ q b n T start e W F mx K U B0 N v cap (A.succ v) v
      ctx hr hout hEnd hK hU hg hcap hv hB0 hpay hframe
  have hcat':MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) (A.add v (nv M 5))) U B0 U0:=by
    rw [←hK];exact hcat
  have hhead0:=concatenatedHead3451 A P U B0 U0 N (unitTokens3459 A P v) hcat'
  have hCode:∀j c,SignedUnit3331 M v A.zero j c→RawCodeI M B0 j c:=fun j c h=>unitWordCode3459 A P v A.zero B0 j c hB0 h
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  have hval0(a:A.α):GlobalRawVerifier M U0 a (A.add N (unitTokens3459 A P v))↔GlobalRawVerifier M U a N∧¬(M).bit v a:=by
    have hh:=concatenatedUnitVal3451 A P U B0 U0 a N v A.zero cap hU hg hcap (Or.inl rfl) hv hCode hcat'
    simpa [hz] using hh
  have hround:=chosenPrefixRound3467 A P q b n T start (fullReturnTime3479 A P start K v) W v F U N U0 U1 src d q' b' n' t Z false
    hsolve hprefix hU hN hsat hhead0 hhead1 hval0 hval1 hrec hkeep
    ⟨fun _=>rfl,fun _=>hbit⟩
  exact ⟨U1,hnext,hhead1,hg1,hcap1,hround.1,hround.2⟩

#print axioms actualNoGreedy3483
end ATG.PAResearch.Z3483
