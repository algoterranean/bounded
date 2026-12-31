import GreedyLoop3483
import GlobalBudget3479
import PaidRound3479
namespace ATG.PAResearch.Z3483
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467 ATG.PAResearch.Z3475
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The remaining source-core obligation is an actual historical
-- firstRecord for the literal negative child and an actual returned
-- frame of the same compiled history. It may not be replaced by a
-- correct sign oracle. Both complete physical return paths are proved
-- below, with their respective costs.
def CoreReply3483(q0 n T call W F mx K U B U0 r src other:A.α):Prop:=
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 ∃spent q' b' n' t Z, ∃ans:Bool,
   Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M src Z U0) (firstRecord ans) ∧
   (if ans then
      leP A (A.succ spent) other ∧
      ReboundFrame A P q b n T (A.add call spent)
        (A.add (num M 67) (rewindOrdinal3436 A P q0 0)) (A.succ n) (A.succ mx)
        mx (A.add K (unitLength3459 A P r)) U0 (A.succ r) r W
    else
      leP A (A.add spent (flipElapsed3479 A P K (A.succ r))) other ∧
      ClearFrame A P q b n T (A.add call spent) (num M 24) (A.succ n) (A.succ mx)
        mx K U (A.succ r) (unitLength3459 A P r) B r W)

include P in
theorem unitRawLengthAdd3483(N r:A.α):
 A.add (A.mul (nv M 3) N) (unitLength3459 A P r)=
 A.mul (nv M 3) (A.add N (unitTokens3459 A P r)):=by
 unfold unitLength3459
 rw [mul_add A C]

include P in
theorem nextRoundGap3483(r mx:A.α)(hr:ltP A r mx):
 ∃d,A.add (A.succ (A.succ r)) d=A.succ mx:=by
 obtain ⟨d,hd⟩:=hr
 refine ⟨d,?_⟩
 rw [succ_add A C,succ_add A C]
 rw [(C).addS] at hd
 exact congrArg A.succ hd

-- Clock/resource induction from an actual state13 packet to the next.
-- For the source phase only, use the explicit historical core bridge:
-- the callback is required on the *actually constructed negative
-- child* U0, with the full exact physical state67 entry.
include P in
theorem greedyPaidStep3483(ρ:A.Env)(q0 b0 E0 R0 n T e W F cap K₀ base other r row N U degree:A.α)
 (ctx:WidthCtx A P ρ (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T e W F)
 (hsrc:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision))
 (hBits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e)
 (hR:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W)
 (hsolve:∀z,¬NumericBad A P E0 degree z)
 (hr:ltP A r (A.succ cap))
 (hTape:leP A (tapeCap3479 A P K₀ (A.succ cap)) T)
 (hBudget:leP A (finalBudget3479 A P base K₀ (A.succ cap) other) T)
 (hp:GreedyPacket3483 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T W F cap K₀ base
    (A.add (wrapperCap3479 A P K₀ (A.succ cap)) other) r row N U)
 (core:∀call B U0,
   UnitWord3459 A P r A.zero B →
   MarkedConcat3443 A P (A.mul (nv M 3) N) (unitLength3459 A P r) U B U0 →
   ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T call (num M 67)
     (A.succ n) (A.succ (A.succ cap)) (A.succ cap) (A.mul (nv M 3) N) U
     (A.succ r) (unitLength3459 A P r) B r W →
   QuerySlice3443 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T call
     (A.succ cap) (A.add (A.mul (nv M 3) N) (unitLength3459 A P r)) W U0 →
   CoreReply3483 A P q0 n T call W F (A.succ cap) (A.mul (nv M 3) N) U B U0 r E0 other):
 GreedyExists3483 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T W F cap K₀ base
   (A.add (wrapperCap3479 A P K₀ (A.succ cap)) other) (A.succ r):=by
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let mx:=A.succ cap
 let K:=A.mul (nv M 3) N
 let cost:=A.add (wrapperCap3479 A P K₀ mx) other
 rcases hp with ⟨hrow,hout,htime,hK,hframe,hN,hhead,hg,hcap,hsat,hprefix⟩
 obtain ⟨d,hd⟩:=nextRoundGap3483 A P r mx hr
 let call:=roundUnitCallTime A P row mx r d K
 have hCall:leP A call T:=globalWrapFits3479 A P row base other K K₀ mx r d T hr hd hK htime hBudget
 have hPay:leP A (A.add (appendBase3447 A mx K) (unitLength3459 A P r)) T:=
   le_trans A C _ _ _ (appendFits3479 A P K K₀ mx r hr hK) hTape
 obtain ⟨B,U0,hB,hclr,hsl,hcat,_,hhead0,hg0,hcap0,_,_⟩:=
   actualRoundCallChild3467 A P ρ q b n T row e W F mx K U r r d N cap ctx hr hout hd hCall hPay rfl rfl hhead hg hcap hframe
 obtain ⟨spent,q',b',n',t,Z,ans,hrec,hreturn⟩:=core call B U0 hB hcat hclr hsl
 let ret:=A.add call spent
 have hv:leP A r cap:=(lt_succ_le A C _ _).mp hr
 have hKnext:leP A (A.mul (nv M 3) (A.add N (unitTokens3459 A P r))) (queryCap3479 A P K₀ mx (A.succ r)):=by
   rw [←unitRawLengthAdd3483 A P]
   exact queryCapStep3479 A P K K₀ mx r hK hr
 have hrowRet:leP A row ret:=by
   have hCallEq:=roundUnitCallTimeExact3471 A P row mx r d K hd
   dsimp [ret,call]
   rw [hCallEq]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
 -- Retention of each old output bit across the true physical history;
 -- just the actual history and the elapsed interval, no extra promise.
 have shift(hret:leP A ret T):OutPrefixSem3467 A P q b n T ret W r U F:=by
   obtain ⟨del,hdel⟩:=hrowRet
   have hh:leP A (A.add row del) T:=hdel ▸ hret
   rw [←hdel]
   exact prefixSemRetained3467 A P q b n T row r W del e F U ctx.hBody hh hout hframe.2 hprefix
 cases ans
 · change leP A (A.add spent (flipElapsed3479 A P K (A.succ r))) other ∧ _ at hreturn
   obtain ⟨hspent,hfr⟩:=hreturn
   have hlast:leP A (fullReturnTime3479 A P ret K r) T:=by
     rw [fullReturnTimeExact3479 A P]
     change leP A (A.add (A.add call spent) (flipElapsed3479 A P K (A.succ r))) T
     rw [add_assoc A C]
     exact globalCallFits3479 A P row base _ other K K₀ mx r d T hr hd hK htime hspent hBudget
   have hret:leP A ret T:=by
     apply le_trans A C _ _ _ _ hlast
     rw [fullReturnTimeExact3479 A P];exact add_ge_left A _ _
   obtain ⟨U1,hnext,hhead1,hg1,hcap1,hsat1,hsem1⟩:=
     actualNoGreedy3483 A P ρ q b n T ret e W F mx K U U0 B N r cap E0 degree q' b' n' t Z
       ctx hv rfl hout hlast rfl hhead hN hg hcap hB hcat hPay hfr hsolve hrec (shift hret) hsat
   have hbound:leP A (fullReturnTime3479 A P ret K r) (A.add base (A.mul cost (A.succ r))):=by
     rw [fullReturnTimeExact3479 A P]
     change leP A (A.add (A.add call spent) (flipElapsed3479 A P K (A.succ r))) _
     rw [add_assoc A C]
     exact totalPotentialStep3479 A P row base _ other K K₀ mx r d hr hd hK htime hspent
   have hout':leP A (A.succ r) T:=by
     -- Paid tape cap contains at least the semantic width.
     apply le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hr)
     exact le_trans A C _ _ _ (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C mx)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C (A.succ mx))) (add_ge_left A _ _))) hTape
   rw [unitRawLengthAdd3483 A P] at hnext
   exact ⟨_,_,U1,hlast,hout',hbound,hKnext,hnext,unitTokensPositive3459 A P r N,hhead1,hg1,hcap1,hsat1,hsem1⟩
 · change leP A (A.succ spent) other ∧ _ at hreturn
   obtain ⟨hspent,hfr⟩:=hreturn
   have hlast:leP A (A.succ ret) T:=by
     change leP A (A.succ (A.add call spent)) T
     rw [←(C).addS]
     exact globalCallFits3479 A P row base _ other K K₀ mx r d T hr hd hK htime hspent hBudget
   have ht:ltP A ret T:=(succ_le_lt A C _ _).mp hlast
   obtain ⟨hnext,hhead1,hg1,hcap1,hsat1,hsem1⟩:=
     actualYesGreedy3475 A P q0 b0 E0 R0 n T ret e W F mx K U U0 B N r cap degree q' b' n' t Z
       hsrc hBits hR ctx.hBody ht hv rfl hout rfl hhead hN hg hcap hB hcat hfr hsolve hrec (shift (lt_le A _ _ ht))
   have hbound:leP A (A.succ ret) (A.add base (A.mul cost (A.succ r))):=by
     change leP A (A.succ (A.add call spent)) _
     rw [←(C).addS]
     exact totalPotentialStep3479 A P row base _ other K K₀ mx r d hr hd hK htime hspent
   have hout':leP A (A.succ r) T:=by
     apply le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hr)
     exact le_trans A C _ _ _ (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C mx)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C (A.succ mx))) (add_ge_left A _ _))) hTape
   rw [unitRawLengthAdd3483 A P] at hnext
   exact ⟨_,_,U0,hlast,hout',hbound,hKnext,hnext,unitTokensPositive3459 A P r N,hhead1,hg1,hcap1,hsat1,hsem1⟩

#print axioms unitRawLengthAdd3483
#print axioms nextRoundGap3483
#print axioms greedyPaidStep3483
end ATG.PAResearch.Z3483
