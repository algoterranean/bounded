import YesReturn3475
import UnitChild3459
namespace ATG.PAResearch.Z3475
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual YES return at source rewind ordinal0 with ordinary source
-- correctness and genuine firstRecord on the actual negative child.
-- Retain negative unit, emit false, return to actual next-round frame,
-- and preserve exact physical prefix semantics and satisfiability.
include P in
theorem actualYesGreedy3475(q0 b0 E0 R0 n T i e W F mx K U U0 B0 N v cap d q' b' n' t Z:A.α)
    (hsrc:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision))
    (hBits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e)
    (hR:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W)
    (hBody:Eval M (stepEnvI M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hv:leP A v cap)(hmx:mx=A.succ cap)(hout:leP A v T)
    (hK:K=A.mul (nv M 3) N)(hU:@RawHead3331 M U N)(hN:ltP A A.zero N)
    (hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
    (hB0:UnitWord3459 A P v A.zero B0)
    (hcat:MarkedConcat3443 A P K (unitLength3459 A P v) U B0 U0)
    (hf:ReboundFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
      (A.add (num M 67) (rewindOrdinal3436 A P q0 0)) (A.succ n) (A.succ mx)
      mx (A.add K (unitLength3459 A P v)) U0 (A.succ v) v W)
    (hsolve:∀z,¬NumericBad A P E0 d z)
    (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M E0 Z U0) (firstRecord true))
    (hprefix:OutPrefixSem3467 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i W v U F):
    let q:=wrapQ A P q0
    let b:=(M).length (A.succ q)
    let N':=A.add N (unitTokens3459 A P v)
    ReboundFrame A P q b n T (A.succ i) (num M 13) (A.succ n) (A.succ mx)
      mx (A.add K (unitLength3459 A P v)) U0 (A.succ v) (A.succ v) W∧
      @RawHead3331 M U0 N'∧GlobalRawGrammar M (GlobalRawCode M U0 N') N'∧MaxName3331 (GlobalRawCode M U0 N') cap∧
      NumericSat A P U0∧OutPrefixSem3467 A P q b n T (A.succ i) W (A.succ v) U0 F:=by
  have hr:leP A (A.succ v) mx:=by rw [hmx];exact ATG.PAResearch.A3417.succMono A P _ _ hv
  obtain ⟨hnext,hbound,hbit,hkeep⟩:=actualYesRebound3475 A P q0 b0 E0 R0 n T i e W F mx
    (A.add K (unitLength3459 A P v)) U0 (A.succ v) v hsrc hBits hR hBody ht hr hout hf
  have hcat':MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) (A.add v (nv M 5))) U B0 U0:=by
    rw [←hK];exact hcat
  have hhead0:=concatenatedHead3451 A P U B0 U0 N (unitTokens3459 A P v) hcat'
  have hCode:∀j c,SignedUnit3331 M v A.zero j c→RawCodeI M B0 j c:=fun j c h=>unitWordCode3459 A P v A.zero B0 j c hB0 h
  obtain ⟨hg0,hcap0⟩:=concatenatedUnitGrammar3451 A P U B0 U0 N v A.zero cap hg hcap (Or.inl rfl) hv hCode hcat'
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  have hval0(a:A.α):GlobalRawVerifier M U0 a (A.add N (unitTokens3459 A P v))↔GlobalRawVerifier M U a N∧¬(M).bit v a:=by
    have hh:=concatenatedUnitVal3451 A P U B0 U0 a N v A.zero cap hU hg hcap (Or.inl rfl) hv hCode hcat'
    simpa [hz] using hh
  obtain ⟨hsat,hsem⟩:=yesPrefixChoice3475 A P _ _ n T i (A.succ i) W v F U N U0 E0 d q' b' n' t Z
    hsolve hprefix hU hN hhead0 hval0 hrec hkeep hbit
  exact ⟨hnext,hhead0,hg0,hcap0,hsat,hsem⟩

#print axioms actualYesGreedy3475
end ATG.PAResearch.Z3475
