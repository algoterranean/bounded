import FlipWrite3467
import UnitChild3459
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact state26 at the appended negative sign bit. The actual
-- historical local write produces a positive numeric child with
-- the same original grammar maximum and exact positive-unit Val.
include P in
theorem actualFlipWriteChild3467(ρ:A.Env)(q b n T i e W F mx K U U0 B0 N v cap r out prev:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hr:leP A r mx)(hout:leP A out T)
    (hK:K=A.mul (nv M 3) N)(hU:@RawHead3331 M U N)
    (hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
    (hv:leP A v cap)(hB0:UnitWord3459 A P v A.zero B0)
    (hcat:MarkedConcat3443 A P K (unitLength3459 A P v) U B0 U0)
    (hprev:A.succ prev=A.add (queryBase3431 A mx) (A.add K (num M 5)))
    (hframe:ReboundFrame A P q b n T i (num M 26) (A.succ n)
      (A.add (queryBase3431 A mx) (A.add K (num M 5))) mx (A.add K (unitLength3459 A P v)) U0 r out W):
    ∃B1 U1,UnitWord3459 A P v (oneA A) B1∧
      MarkedConcat3443 A P K (unitLength3459 A P v) U B1 U1∧
      ReboundFrame A P q b n T (A.succ i) (num M 27) (A.succ n) prev mx (A.add K (unitLength3459 A P v)) U1 r out W∧
      @RawHead3331 M U1 (A.add N (unitTokens3459 A P v))∧
      GlobalRawGrammar M (GlobalRawCode M U1 (A.add N (unitTokens3459 A P v))) (A.add N (unitTokens3459 A P v))∧
      MaxName3331 (GlobalRawCode M U1 (A.add N (unitTokens3459 A P v))) cap∧
      (∀a,GlobalRawVerifier M U1 a (A.add N (unitTokens3459 A P v))↔GlobalRawVerifier M U a N∧(M).bit v a):=by
  obtain ⟨B1,U1,hB1,hcat1,hbit,hpos,hneg⟩:=actualConcatFlip3467 A P K U v B0 U0 hB0 hcat
  have hf:=add_lt_mono_left A C _ _ K (signOffsetPaid3467 A P v)
  have hw:=actualFlipWrite3467 A P ρ q b n T i e W F mx (A.add K (unitLength3459 A P v)) U0 U1 r out
    (A.add K (num M 5)) prev ctx ht hr hout hf hprev hpos hbit hframe
  have hcat':MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) (A.add v (nv M 5))) U B1 U1:=by
    rw [←hK];exact hcat1
  have hCode:∀j c,SignedUnit3331 M v (oneA A) j c→RawCodeI M B1 j c:=fun j c h=>unitWordCode3459 A P v (oneA A) B1 j c hB1 h
  have hhead:=concatenatedHead3451 A P U B1 U1 N (unitTokens3459 A P v) hcat'
  obtain ⟨hg',hcap'⟩:=concatenatedUnitGrammar3451 A P U B1 U1 N v (oneA A) cap hg hcap (Or.inr rfl) hv hCode hcat'
  refine ⟨B1,U1,hB1,hcat1,hw,hhead,hg',hcap',?_⟩
  intro a
  have hh:=concatenatedUnitVal3451 A P U B1 U1 a N v (oneA A) cap hU hg hcap (Or.inr rfl) hv hCode hcat'
  simpa using hh

#print axioms actualFlipWriteChild3467
end ATG.PAResearch.Z3467
