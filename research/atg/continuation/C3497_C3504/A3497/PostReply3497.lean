import GreedyPaidReturn3483
import ZeroReadback3481
import LeftCleanReturn3489
import UnitChild3459
namespace ATG.PAResearch.A3497
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

open ATG.PAResearch.Z3475 ATG.PAResearch.Z3483 ATG.PAResearch.A3481 ATG.PAResearch.A3489 ATG.PAResearch.D3452

-- Completed rather than preterminal YES, including direct-left return.
def CoreReplyPost3497(q0 n T call W F mx K U B U0 r src other:A.α):Prop:=
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 ∃spent q' b' n' t Z, ∃ans:Bool,
   Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M src Z U0) (firstRecord ans) ∧
   (if ans then
      leP A spent other ∧
      ReboundFrame A P q b n T (A.add call spent) (num M 13) (A.succ n) (A.succ mx)
        mx (A.add K (unitLength3459 A P r)) U0 (A.succ r) (A.succ r) W ∧
      ¬(M).bit (sOutBit M q b n T (A.add call spent) r) W
    else
      leP A (A.add spent (flipElapsed3479 A P K (A.succ r))) other ∧
      ClearFrame A P q b n T (A.add call spent) (num M 24) (A.succ n) (A.succ mx)
        mx K U (A.succ r) (unitLength3459 A P r) B r W)

-- The genuine completed core return, on exactly the negative child
-- already packed before entering the source simulation. No assumed
-- preterminal rewind state (the direct-left route never visits it).
include P in
theorem postReplyFromReturn3497(q0 n T call W F mx K U B U0 r src other spent q' b' n' t Z:A.α)(ans:Bool)
 (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M src Z U0) (firstRecord ans))
 (hr:leP A (A.succ r) mx)
 (hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hcost:if ans then leP A spent other else leP A (A.add spent (flipElapsed3479 A P K (A.succ r))) other)
 (hret:Returned3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add call spent)
   mx K U (A.succ r) (unitLength3459 A P r) B r W (if ans then 0 else 1)):
 CoreReplyPost3497 A P q0 n T call W F mx K U B U0 r src other:=by
 refine ⟨spent,q',b',n',t,Z,ans,hrec,?_⟩
 cases ans
 · exact ⟨hcost,hret⟩
 · obtain ⟨hf,hbit⟩:=returnZeroRebound3481 A P _ _ n T (A.add call spent) mx K U (A.succ r)
     (unitLength3459 A P r) B U0 r W hr hcat.2.2.1 hcat.2.2.2 hret
   exact ⟨hcost,hf,hbit⟩

-- Completed YES semantic step: the physical output bit was already
-- emitted. Reuse the verified choice proof at the same row.
include P in
theorem actualYesPostGreedy3497(q0 b0 E0 R0 n T i e W F mx K U U0 B0 N v cap d q' b' n' t Z:A.α)
    (hv:leP A v cap)(hmx:mx=A.succ cap)
    (hK:K=A.mul (nv M 3) N)(hU:@RawHead3331 M U N)(hN:ltP A A.zero N)
    (hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
    (hB0:UnitWord3459 A P v A.zero B0)
    (hcat:MarkedConcat3443 A P K (unitLength3459 A P v) U B0 U0)
    (hf:ReboundFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
      (num M 13) (A.succ n) (A.succ mx)
      mx (A.add K (unitLength3459 A P v)) U0 (A.succ v) (A.succ v) W)
    (hbit:¬(M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i v) W)
    (hsolve:∀z,¬NumericBad A P E0 d z)
    (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M E0 Z U0) (firstRecord true))
    (hprefix:OutPrefixSem3467 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i W v U F):
    let q:=wrapQ A P q0
    let b:=(M).length (A.succ q)
    let N':=A.add N (unitTokens3459 A P v)
    ReboundFrame A P q b n T i (num M 13) (A.succ n) (A.succ mx)
      mx (A.add K (unitLength3459 A P v)) U0 (A.succ v) (A.succ v) W∧
      @RawHead3331 M U0 N'∧GlobalRawGrammar M (GlobalRawCode M U0 N') N'∧MaxName3331 (GlobalRawCode M U0 N') cap∧
      NumericSat A P U0∧OutPrefixSem3467 A P q b n T i W (A.succ v) U0 F:=by
  have hcat':MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) (A.add v (nv M 5))) U B0 U0:=by
    rw [←hK];exact hcat
  have hhead0:=concatenatedHead3451 A P U B0 U0 N (unitTokens3459 A P v) hcat'
  have hCode:∀j c,SignedUnit3331 M v A.zero j c→RawCodeI M B0 j c:=fun j c h=>unitWordCode3459 A P v A.zero B0 j c hB0 h
  obtain ⟨hg0,hcap0⟩:=concatenatedUnitGrammar3451 A P U B0 U0 N v A.zero cap hg hcap (Or.inl rfl) hv hCode hcat'
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  have hval0(a:A.α):GlobalRawVerifier M U0 a (A.add N (unitTokens3459 A P v))↔GlobalRawVerifier M U a N∧¬(M).bit v a:=by
    have hh:=concatenatedUnitVal3451 A P U B0 U0 a N v A.zero cap hU hg hcap (Or.inl rfl) hv hCode hcat'
    simpa [hz] using hh
  obtain ⟨hsat,hsem⟩:=yesPrefixChoice3475 A P _ _ n T i i W v F U N U0 E0 d q' b' n' t Z
    hsolve hprefix hU hN hhead0 hval0 hrec (fun _ _=>Iff.rfl) hbit
  exact ⟨hf,hhead0,hg0,hcap0,hsat,hsem⟩


#print axioms postReplyFromReturn3497
#print axioms actualYesPostGreedy3497
end ATG.PAResearch.A3497
