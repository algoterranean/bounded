import LivePhysical3513
import SourceHorizon3491
import TerminalUnique3269
namespace ATG.PAResearch.A3513
open ATG.PAResearch.A3505 ATG.PAResearch.L3269 ATG.PAResearch.L3237 ATG.PAResearch.L3261 ATG.PAResearch.Z3491
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3444
open ATG.PAResearch.D3436 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.Z3499
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443
open ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Extract actual live destination in original E/R rank from the genuine
-- original nextStateI field. The source firstRecord is still live at
-- the next row. Its own Z prefix may differ, so transport rank bits.
include P in
theorem liveDestination3513(q b n T E0 R Z U i rid:A.α)(ans:Bool)
 (hsrc:Static3229 A P q b E0 R)
 (hrec:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E0 Z U) (firstRecord ans))
 (hi:ltP A (A.succ i) T)(hn:nextStateI M q b n T i rid E0 Z):
 ∃z,ltP A z q∧(M).bit (stateAtI M q b n T (A.succ i) z) Z∧destRel3229 A P q b E0 R rid z:=by
 obtain ⟨hv,⟨_,hlive⟩,_⟩:=(firstRecordExact3229 A P q b n T E0 Z U ans).mp hrec
 have hg:=prefixFromTrace3269 A P q b n T E0 Z U hv
 obtain ⟨s,hs,hflag,hbits⟩:=hn
 rw [scEq3005 A P] at hflag
 have hsP:leP A s (A.succ q):=by simpa [scEq3005 A P] using hs
 have hsq:=liveState3269 A P q b n T (A.succ i) s Z hs hflag (hlive _ hi)
 have hRank:RankSame3237 A P R Z b s:=(staticRankCopies3237 A P q b q b E0 R Z hsrc hg.static).2.2 _ hsP
 exact ⟨s,hsq,hflag,hsP,fun j hj=>(hbits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).trans (hRank j hj).symm⟩

-- No original selected read tuple needed. The already checked macro
-- prefix exports the actual nextStateI/nextInputI fields and exact
-- current phase26. Source live proof supplies destination/side, no
-- hypothetical later native frame.
include P in
theorem liveFields3513(q b E0 R n T i e W F mx K U r len B U0 out srcT srcI Z rid h:A.α)
 (side:Fin 3)(ans:Bool)(V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E0 R n T e W F)
 (hpaid:ltP A (A.succ i) T)
 (hrec:Eval M (stepEnvI M q b (A.add K len) srcT A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans))
 (hi:ltP A (A.succ srcI) srcT)
 (hn:nextStateI M q b (A.add K len) srcT srcI rid E0 Z)
 (hin:nextInputI M q b (A.add K len) srcT srcI rid h E0 Z)
 (hrid:ltP A rid (A.mul (num M 972) q))
 (hside:VirtualSide3444 A (A.add K len) h side.val)
 (hr:leP A r mx)(hcat:MarkedConcat3443 A P K len U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U r len B (num M 1) p)(hW:V (num M 0) A.zero=num M 2)
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
   (coreOrdinal3468 A P q rid side.val 26 0) (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:leP A out T)(hhot:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i out) W):
 ∃row z h', ∃next:Fin 3,
   (row=A.succ i∨row=A.succ (A.succ i)) ∧
   ltP A z q∧(M).bit (stateAtI M q b (A.add K len) srcT (A.succ srcI) z) Z∧
   leP A h' (sc M (A.add K len))∧(M).bit (inputAtI M q b (A.add K len) srcT (A.succ srcI) h') Z∧
   VirtualSide3444 A (A.add K len) h' next.val∧
   SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T row
      (coreOrdinal3468 A P q z next.val 1 0) (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h')) V∧
   (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T row out) W:=by
 obtain ⟨z,hz,hzbit,hd⟩:=liveDestination3513 A P q b (A.add K len) srcT E0 R Z U0 srcI rid ans ctx.source hrec hi hn
 obtain ⟨m,hm,hact,h',hh',hhb',hmove⟩:=hin
 obtain ⟨mv,hmv,he⟩:=finiteIndex2973 A P m 2 hm
 subst m
 have hmv':mv<3:=by omega
 rw [scEq3005 A P] at hhb'
 let ns:=virtualSide3444 A (A.add K len) h'
 have hnext:VirtualSide3444 A (A.add K len) h' ns:=virtualSideExact3444 A P (A.add K len) h' (by simpa [scEq3005 A P] using hh')
 have hns:ns<3:=by rcases hnext with ⟨he,_⟩|⟨he,_,_⟩|⟨he,_⟩ <;> omega
 let next:Fin 3:=⟨ns,hns⟩
 obtain ⟨row,hrow,hf',ho'⟩:=liveSelected3513 A P q b E0 R n T i e W F mx K U r len B U0 out rid z h h' side next mv V ctx hpaid
    hrid hz hmv' hd hact hside hnext hmove hr hcat hV hW hf hout hhot
 exact ⟨row,z,h',next,hrow,hz,hzbit,hh',hhb',hnext,hf',ho'⟩
#print axioms liveDestination3513
#print axioms liveFields3513
end ATG.PAResearch.A3513
