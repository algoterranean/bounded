import PaidTerminal3497
import TerminalFields3513
import FinishBudget3497
import CallCost3511
namespace ATG.PAResearch.A3513
open ATG.PAResearch.A3497 ATG.PAResearch.ROOT3511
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

open ATG.PAResearch.D3468
open ATG.PAResearch.Z3499
include P in
theorem terminalReplyFields3513(q b E0 R0 n T call elapsed e W F mx K U r B U0
    srcT srcI Z rid h cols other:A.α)(side:Fin 3)(ans:Bool)(V:A.α→A.α→A.α)
 (ctx:CoreCtx3452 A P q b E0 R0 n T e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) srcT A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans))
 (hpred:srcT=A.succ srcI)
 (hn:nextStateI M q b (A.add K (unitLength3459 A P r)) srcT srcI rid E0 Z)
 (hin:nextInputI M q b (A.add K (unitLength3459 A P r)) srcT srcI rid h E0 Z)
 (hrid:ltP A rid (A.mul (num M 972) q))
 (hside:VirtualSide3444 A (A.add K (unitLength3459 A P r)) h side.val)
 (hr:leP A (A.succ r) mx)(hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U (A.succ r) (unitLength3459 A P r) B (num M 1) p)
 (hg:GridMatches3452 A P q b (A.add K (unitLength3459 A P r)) srcT srcT Z cols (V (num M 0)))
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add call elapsed)
    (coreOrdinal3468 A P q rid side.val 26 0)
    (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:leP A r T)(hhot:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add call elapsed) r) W)
 (hHorizon:leP A (A.add call (finishBudget3497 A P elapsed cols K (unitLength3459 A P r))) T)
 (hCost:if ans then leP A (finishBudget3497 A P elapsed cols K (unitLength3459 A P r)) other else
    leP A (A.add (finishBudget3497 A P elapsed cols K (unitLength3459 A P r)) (flipElapsed3479 A P K (A.succ r))) other):
 CoreReplyPost3497 A P q n T call W F mx K U B U0 r E0 other:=by
 let len:=unitLength3459 A P r
 let i:=A.add call elapsed
 have hTwo:A.add i (num M 2)=A.succ (A.succ i):=by
   rw [numSucc2973 A P 1,numSucc2973 A P 0,(C).addS,(C).addS,show num M 0=A.zero by rfl,(C).add0]
 have hPaid:ltP A (A.succ i) T:=by
   apply (succ_le_lt A C _ _).mp
   rw [←hTwo]
   apply L2525.le_trans A C _ _ _ _ hHorizon
   rw [add_assoc A C]
   apply add_mono_left A C
   exact add_ge_left A _ _
 obtain ⟨row,h',side',v',hrow,hh',hhb',hside',hv',hgood',hread',hfind,hout',hkeep⟩:=
   terminalFields3513 A P q b E0 R0 n T i e W F mx K U (A.succ r) len B U0 r srcT srcI Z rid h side ans V ctx hPaid
     hrec hpred hn hin hrid hside hr hcat hV hg.1 hf hout hhot
 let sg:=recordSign3499 ans
 let D:CleanData3489 A P:={
   q0:=q,b0:=b,E0:=E0,R0:=R0,n:=n,T:=T,e:=e,W:=W,F:=F,mx:=mx,K:=K,U:=U,r:=A.succ r,a:=len,B:=B,out:=r,
   h:=A.add (A.succ mx) h',v:=v',side:=side',sg:=sg.val,V:=V (num M 0),
   ctx:=ctx,ho:=hout,hv:=hv',hsg:=sg.isLt,hread:=(hV _).symm.trans hread' }
 have hFind:FindFrame3489 A P D row (A.succ A.zero):=
   findEntry3497 A P D row V (by intro p;rfl) hV hfind hout'
 obtain ⟨δ,hδ,hrowEq⟩:∃δ,leP A δ (num M 2)∧row=A.add i δ:=by
   rcases hrow with he|he
   · refine ⟨num M 1,numMono2965 A P 1 2 (by decide),?_⟩
     rw [he,numSucc2973 A P 0,(C).addS,show num M 0=A.zero by rfl,(C).add0]
   · exact ⟨num M 2,L2525.le_refl A C _,he.trans hTwo.symm⟩
 let spent0:=A.add elapsed δ
 have hentry:FindFrame3489 A P D (A.add call spent0) (A.succ A.zero):=by
   unfold spent0;rw [←add_assoc A C,←hrowEq];exact hFind
 let L:=A.mul (num M 15) cols
 let Ulen:=A.add K len
 let full:=A.add spent0 (A.add (A.succ (A.add L L)) (A.succ (A.succ Ulen)))
 have hfull:leP A full (finishBudget3497 A P elapsed cols K len):=by
   apply addMono3479 A P
   · exact add_mono_left A C _ _ elapsed hδ
   · exact L2525.le_refl A C _
 have hEnd':leP A (A.add call full) T:=L2525.le_trans A C _ _ _ (add_mono_left A C _ _ call hfull) hHorizon
 have hcost':if ans then leP A full other else leP A (A.add full (flipElapsed3479 A P K (A.succ r))) other:=by
   cases ans
   · exact L2525.le_trans A C _ _ _ (addMono3479 A P _ _ _ _ hfull (L2525.le_refl A C _)) hCost
   · exact L2525.le_trans A C _ _ _ hfull hCost
 have hhbound:leP A h' (A.succ Ulen):=by simpa [Ulen,scEq3005 A P] using hh'
 obtain ⟨hPay,hCost'⟩:=entryUniformCost3497 A P call spent0 L h' Ulen T other (flipElapsed3479 A P K (A.succ r)) ans hhbound hEnd' hcost'
 have hsign:D.sg=(if ans then 0 else 1):=by cases ans <;> rfl
 exact terminalEntryReply3497 A P D call spent0 h' cols U0 other srcT Z ans hrec hg hsign rfl rfl hcat hr hside' rfl hentry hPay hCost'

include P in
theorem wholeCoreTerminal3513(q b E0 R0 n T call row e W F mx K U r B U0
    srcT srcI Z rid h other:A.α)(side:Fin 3)(ans:Bool)(V:A.α→A.α→A.α)
 (ctx:CoreCtx3452 A P q b E0 R0 n T e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) srcT A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans))
 (hpred:srcT=A.succ srcI)
 (hn:nextStateI M q b (A.add K (unitLength3459 A P r)) srcT srcI rid E0 Z)
 (hin:nextInputI M q b (A.add K (unitLength3459 A P r)) srcT srcI rid h E0 Z)
 (hrid:ltP A rid (A.mul (num M 972) q))
 (hside:VirtualSide3444 A (A.add K (unitLength3459 A P r)) h side.val)
 (hr:leP A (A.succ r) mx)(hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U (A.succ r) (unitLength3459 A P r) B (num M 1) p)
 (hg:GridMatches3452 A P q b (A.add K (unitLength3459 A P r)) srcT srcT Z (A.succ srcT) (V (num M 0)))
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T row
    (coreOrdinal3468 A P q rid side.val 26 0)
    (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:leP A r T)(hhot:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T row r) W)
 (hLower:leP A call row)
 (hUpper:leP A row (A.add call (A.add (num M 33) (A.mul (macroCost3511 A P srcT) srcT))))
 (hHorizon:leP A (A.add call (callReserve3511 A P srcT (A.add K (unitLength3459 A P r)))) T)
 (hBudget:leP A (A.add (callReserve3511 A P srcT (A.add K (unitLength3459 A P r)))
      (flipElapsed3479 A P K (A.succ r))) other):
 CoreReplyPost3497 A P q n T call W F mx K U B U0 r E0 other:=by
 obtain ⟨elapsed,hElapsed⟩:=hLower
 have hE:leP A elapsed (A.add (num M 33) (A.mul (macroCost3511 A P srcT) srcT)):=by
   obtain ⟨δ,hδ⟩:=hUpper
   rw [←hElapsed,add_assoc A C] at hδ
   exact ⟨δ,add_cancel_left A C _ _ call hδ⟩
 have hb:leP A (finishBudget3497 A P elapsed (A.succ srcT) K (unitLength3459 A P r))
   (callReserve3511 A P srcT (A.add K (unitLength3459 A P r))):=
   finishCapBound3497 A P elapsed (A.succ srcT) K (unitLength3459 A P r) _ _ _ hE (L2525.le_refl A C _) (L2525.le_refl A C _)
 have ht:=L2525.le_trans A C _ _ _ (add_mono_left A C _ _ call hb) hHorizon
 have hcost:if ans then leP A (finishBudget3497 A P elapsed (A.succ srcT) K (unitLength3459 A P r)) other else
    leP A (A.add (finishBudget3497 A P elapsed (A.succ srcT) K (unitLength3459 A P r)) (flipElapsed3479 A P K (A.succ r))) other:=by
   cases ans
   · exact L2525.le_trans A C _ _ _ (addMono3479 A P _ _ _ _ hb (L2525.le_refl A C _)) hBudget
   · exact L2525.le_trans A C _ _ _ hb (L2525.le_trans A C _ _ _ (add_ge_left A _ _) hBudget)
 rw [←hElapsed] at hf hhot
 exact terminalReplyFields3513 A P q b E0 R0 n T call elapsed e W F mx K U r B U0
   srcT srcI Z rid h (A.succ srcT) other side ans V ctx hrec hpred hn hin hrid hside hr hcat hV hg hf hout hhot ht hcost

#print axioms terminalReplyFields3513
#print axioms wholeCoreTerminal3513
end ATG.PAResearch.A3513
