import UnitCall3465
import UnitChild3459
import PrefixRound3467
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.A3465 ATG.PAResearch.A3457 ATG.PAResearch.A3441
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Genuine later-round state13 with r consumed metadata, arbitrary
-- internal previous query length K, original input n and old output out
-- reaches actual source call entry state67 on the very same W.
-- Literal readback U0 is exactly prior query U plus negative unit r.
include P in
theorem actualRoundCallChild3467(ρ:A.Env)(q b n T start e W F mx K U v out d N cap:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hv:ltP A v mx)(hout:leP A out T)
    (hgap:A.add (A.succ (A.succ v)) d=A.succ mx)
    (hEnd:leP A (roundUnitCallTime A P start mx v d K) T)
    (hpay:leP A (A.add (appendBase3447 A mx K) (unitLength3459 A P v)) T)
    (hK:K=A.mul (nv M 3) N)(hmx:mx=A.succ cap)
    (hU:@RawHead3331 M U N)(hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
    (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U v out W):
    let row:=roundUnitCallTime A P start mx v d K
    let K':=A.add K (unitLength3459 A P v)
    let N':=A.add N (unitTokens3459 A P v)
    ∃B U0,UnitWord3459 A P v A.zero B∧
      ClearFrame A P q b n T row (num M 67) (A.succ n) (A.succ mx) mx K U (A.succ v) (unitLength3459 A P v) B out W∧
      QuerySlice3443 A P q b n T row mx K' W U0∧
      MarkedConcat3443 A P K (unitLength3459 A P v) U B U0∧
      ReboundFrame A P q b n T row (num M 67) (A.succ n) (A.succ mx) mx K' U0 (A.succ v) out W∧
      @RawHead3331 M U0 N'∧GlobalRawGrammar M (GlobalRawCode M U0 N') N'∧
      MaxName3331 (GlobalRawCode M U0 N') cap∧
      (∀a,GlobalRawVerifier M U0 a N'↔GlobalRawVerifier M U a N∧¬(M).bit v a)∧
      (∀U',QuerySlice3443 A P q b n T row mx K' W U'→U'=U0):=by
  obtain ⟨B,hB,hclear⟩:=actualRoundUnitCall A P ρ q b n T start e W F mx K U v out d ctx hv hout hgap hEnd hf
  have hvc:leP A v cap:=(lt_succ_le A C _ _).mp (hmx ▸ hv)
  have hc:leP A (A.succ v) mx:=(succ_le_lt A C _ _).mpr hv
  obtain ⟨U0,hread,hcat,hReb,hhead,hg',hcap',hval,huniq⟩:=
    clearUnitChild3459 A P q b n T (roundUnitCallTime A P start mx v d K) (num M 67) (A.succ n)
      (A.succ mx) mx K N U (A.succ v) v A.zero B out W cap hK hU hg hcap (Or.inl rfl) hvc hc hB hpay hclear
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  exact ⟨B,U0,hB,hclear,hread,hcat,hReb,hhead,hg',hcap',fun a=>by simpa [hz] using hval a,huniq⟩

#print axioms actualRoundCallChild3467
end ATG.PAResearch.Z3467
