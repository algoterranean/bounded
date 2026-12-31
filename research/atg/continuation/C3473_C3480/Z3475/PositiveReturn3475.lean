import FlipBackAll3475
import FlipWriteChild3467
import OutputPrefixInduct3463
namespace ATG.PAResearch.Z3475
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.Z3379 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual sign-bit write and entire arbitrary reverse sweep,
-- followed by the positive-bit emission. Old raw parent token count
-- N and payload K are distinct from frozen original machine input n.
noncomputable def positiveReturnTime3475(start K:A.α):A.α:=
    A.succ (A.add (A.succ start) (A.add K (num M 5)))

include P in
theorem actualPositiveReturn3475(ρ:A.Env)(q b n T start e W F mx K U U0 B0 N v cap r out:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hr:leP A r mx)(hout:leP A out T)
    (hEnd:leP A (positiveReturnTime3475 A P start K) T)
    (hK:K=A.mul (nv M 3) N)(hU:@RawHead3331 M U N)
    (hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
    (hv:leP A v cap)(hB0:UnitWord3459 A P v A.zero B0)
    (hcat:MarkedConcat3443 A P K (unitLength3459 A P v) U B0 U0)
    (hframe:ReboundFrame A P q b n T start (num M 26) (A.succ n)
      (A.add (queryBase3431 A mx) (A.add K (num M 5))) mx (A.add K (unitLength3459 A P v)) U0 r out W):
    let row:=positiveReturnTime3475 A P start K
    let K':=A.add K (unitLength3459 A P v)
    let N':=A.add N (unitTokens3459 A P v)
    ∃B1 U1,UnitWord3459 A P v (oneA A) B1∧MarkedConcat3443 A P K (unitLength3459 A P v) U B1 U1∧
      ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K' U1 r (A.succ out) W∧
      @RawHead3331 M U1 N'∧GlobalRawGrammar M (GlobalRawCode M U1 N') N'∧
      MaxName3331 (GlobalRawCode M U1 N') cap∧
      (∀a,GlobalRawVerifier M U1 a N'↔GlobalRawVerifier M U a N∧(M).bit v a)∧
      leP A (A.succ out) T∧(M).bit (sOutBit M q b n T row out) W∧
      (∀j,ltP A j out→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T row j) W)):=by
  let L:=A.add K (num M 5)
  let prev:=A.add (A.succ mx) L
  have hprev:A.succ prev=A.add (queryBase3431 A mx) L:=by unfold prev queryBase3431;exact (succ_add A C (A.succ mx) L).symm
  have hlt:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
    (le_trans A C _ _ _ (add_ge_left A (A.succ start) L) (lt_le A _ _ ((succ_le_lt A C _ _).mp hEnd)))
  obtain ⟨B1,U1,h1,hcat1,hwrite,hhead,hg1,hcap1,hval⟩:=actualFlipWriteChild3467 A P ρ q b n T start e W F mx K U U0 B0 N v cap r out prev
    ctx hlt hr hout hK hU hg hcap hv hB0 hcat hprev hframe
  have hL:leP A L (A.add K (unitLength3459 A P v)):=
    lt_le A _ _ (add_lt_mono_left A C _ _ K (signOffsetPaid3467 A P v))
  obtain ⟨hnext,hnewBound,hnewBit,_⟩:=flipBackExit3475 A P ρ q b n T (A.succ start) e W F mx (A.add K (unitLength3459 A P v)) U1 r L out ctx hEnd hr hL hout hwrite
  have heq:A.add start (A.succ (A.succ L))=positiveReturnTime3475 A P start K:=by
    unfold positiveReturnTime3475;rw [(C).addS,(C).addS,succ_add A C]
  obtain ⟨_,_,_,_,hkeep⟩:=outputPrefixEnd3463 A P q b n T start out W (A.succ (A.succ L)) e F ctx.hBody
    (heq.symm ▸ hEnd) hout hframe.2
  rw [heq] at hkeep
  exact ⟨B1,U1,h1,hcat1,hnext,hhead,hg1,hcap1,hval,hnewBound,hnewBit,hkeep⟩

#print axioms actualPositiveReturn3475
end ATG.PAResearch.Z3475
