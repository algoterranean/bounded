import WrapperBound3479
import RoundCallChild3467
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.Z3459 ATG.PAResearch.Z3467 ATG.PAResearch.ROOT3471
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3331
open ATG.PAResearch.A3409
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def tapeCap3479(K₀ mx:A.α):A.α :=
 A.add (queryBase3431 A mx) (queryCap3479 A P K₀ mx mx)

include P in
theorem appendFits3479(K K₀ mx r:A.α)
 (hr:ltP A r mx)(hK:leP A K (queryCap3479 A P K₀ mx r)):
 leP A (A.add (appendBase3447 A mx K) (unitLength3459 A P r)) (tapeCap3479 A P K₀ mx):=by
 unfold appendBase3447 tapeCap3479
 rw [add_assoc A C]
 exact add_mono_left A C _ _ _ (queryCapUniform3479 A P _ K₀ mx (A.succ r)
   ((succ_le_lt A C _ _).mpr hr) (queryCapStep3479 A P K K₀ mx r hK hr))

-- Payment of the actual negative-query wrapper is supplied by a single
-- uniform query/tape budget and a local time majorant.
include P in
theorem paidRoundChild3479(ρ:A.Env)(q b n T start e W F mx K K₀ U r out d N cap:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hr:ltP A r mx)(hout:leP A out T)
 (hg:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hKcap:leP A K (queryCap3479 A P K₀ mx r))
 (hTape:leP A (tapeCap3479 A P K₀ mx) T)
 (hTime:leP A (A.add start (wrapperCap3479 A P K₀ mx)) T)
 (hK:K=A.mul (nv M 3) N)(hmx:mx=A.succ cap)
 (hU:@RawHead3331 M U N)(hgr:GlobalRawGrammar M (GlobalRawCode M U N) N)
 (hcap:MaxName3331 (GlobalRawCode M U N) cap)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U r out W):
 let row:=roundUnitCallTime A P start mx r d K
 let K':=A.add K (unitLength3459 A P r)
 let N':=A.add N (unitTokens3459 A P r)
 ∃B U0,UnitWord3459 A P r A.zero B∧
   ClearFrame A P q b n T row (num M 67) (A.succ n) (A.succ mx) mx K U (A.succ r) (unitLength3459 A P r) B out W∧
   QuerySlice3443 A P q b n T row mx K' W U0∧
   MarkedConcat3443 A P K (unitLength3459 A P r) U B U0∧
   ReboundFrame A P q b n T row (num M 67) (A.succ n) (A.succ mx) mx K' U0 (A.succ r) out W∧
   @RawHead3331 M U0 N'∧GlobalRawGrammar M (GlobalRawCode M U0 N') N'∧
   MaxName3331 (GlobalRawCode M U0 N') cap∧
   (∀a,GlobalRawVerifier M U0 a N'↔GlobalRawVerifier M U a N∧¬(M).bit r a)∧
   (∀U',QuerySlice3443 A P q b n T row mx K' W U'→U'=U0)∧
   leP A K' (queryCap3479 A P K₀ mx (A.succ r)):=by
 have ht:=le_trans A C _ _ _ (wrapperCallBound3479 A P start K K₀ mx r d hr hg hKcap) hTime
 have hp:=le_trans A C _ _ _ (appendFits3479 A P K K₀ mx r hr hKcap) hTape
 obtain ⟨B,U0,hB,hclr,hsl,hcat,hreb,hd,hgr',hcap',hval,huniq⟩:=
   actualRoundCallChild3467 A P ρ q b n T start e W F mx K U r out d N cap ctx hr hout hg ht hp hK hmx hU hgr hcap hf
 exact ⟨B,U0,hB,hclr,hsl,hcat,hreb,hd,hgr',hcap',hval,huniq,queryCapStep3479 A P K K₀ mx r hKcap hr⟩

#print axioms appendFits3479
#print axioms paidRoundChild3479
end ATG.PAResearch.ROOT3479
