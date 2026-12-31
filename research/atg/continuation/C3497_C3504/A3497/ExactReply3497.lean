import SelectedReply3497
import LastRowBound3499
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

open ATG.PAResearch.D3468
open ATG.PAResearch.Z3499
include P in
theorem exactTerminalReply3497(q b E0 R0 n T call elapsed e W F mx K U r B U0
    srcT srcI Z s h sa w0 w1 w2 w3 w4 cols other:A.α)(side:Fin 3)(ans:Bool)(V:A.α→A.α→A.α)
 (ctx:CoreCtx3452 A P q b E0 R0 n T e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) srcT A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans))
 (hpred:srcT=A.succ srcI)(hs:ltP A s q)
 (hsb:(M).bit (stateAtI M q b (A.add K (unitLength3459 A P r)) srcT srcI s) Z)
 (hh:leP A h (sc M (A.add K (unitLength3459 A P r))))
 (hhb:(M).bit (inputAtI M q b (A.add K (unitLength3459 A P r)) srcT srcI h) Z)
 (hsa:inputSymbolI M (A.add K (unitLength3459 A P r)) h sa U0)
 (hr0:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 0) w0 Z)
 (hr1:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 1) w1 Z)
 (hr2:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 2) w2 Z)
 (hr3:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 3) w3 Z)
 (hr4:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 4) w4 Z)
 (hside:VirtualSide3444 A (A.add K (unitLength3459 A P r)) h side.val)
 (hr:leP A (A.succ r) mx)(hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U (A.succ r) (unitLength3459 A P r) B (num M 1) p)
 (hg:GridMatches3452 A P q b (A.add K (unitLength3459 A P r)) srcT srcT Z cols (V (num M 0)))
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add call elapsed)
    (coreOrdinal3468 A P q (scanRowI M s sa w0 w1 w2 w3 w4) side.val 26 0)
    (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:leP A r T)(hhot:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add call elapsed) r) W)
 (hHorizon:leP A (A.add call (finishBudget3497 A P elapsed cols K (unitLength3459 A P r))) T)
 (hCost:if ans then leP A (finishBudget3497 A P elapsed cols K (unitLength3459 A P r)) other else
    leP A (A.add (finishBudget3497 A P elapsed cols K (unitLength3459 A P r)) (flipElapsed3479 A P K (A.succ r))) other):
 CoreReplyPost3497 A P q n T call W F mx K U B U0 r E0 other:=by

 have hrid:=actualScanBound3499 A P q b (A.add K (unitLength3459 A P r)) srcT srcI Z U0 s h sa w0 w1 w2 w3 w4
   hs hsa hr0 hr1 hr2 hr3 hr4
 exact selectedTerminalReply3497 A P q b E0 R0 n T call elapsed e W F mx K U r B U0
    srcT srcI Z s h sa w0 w1 w2 w3 w4 cols other side ans V ctx hrec hpred hs hsb hh hhb hsa hr0 hr1 hr2 hr3 hr4
    hrid hside hr hcat hV hg hf hout hhot hHorizon hCost
#print axioms exactTerminalReply3497
end ATG.PAResearch.A3497
