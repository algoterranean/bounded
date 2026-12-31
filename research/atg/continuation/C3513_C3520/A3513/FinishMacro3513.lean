import ExactReply3497
import FinishBudget3497
namespace ATG.PAResearch.A3513
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3459 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479 ATG.PAResearch.A3497
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Concrete output of the last *live* source macro after the old actual
-- source read/choose and five completed work writes/moves. The source
-- input move is still pending, exactly phase26. Current grid names the
-- actual terminal row, not the old row. Its column count is succ srcT.
-- No future return state or new history is assumed.
structure FinishMacro3513(q b n T call W mx K U r B U0 srcT srcI Z emax:A.α) where
 elapsed:A.α
 s:A.α
 h:A.α
 sa:A.α
 w0:A.α
 w1:A.α
 w2:A.α
 w3:A.α
 w4:A.α
 side:Fin 3
 V:A.α→A.α→A.α
 hElapsed:leP A elapsed emax
 hPred:srcT=A.succ srcI
 hState:ltP A s q
 hStateBit:(M).bit (stateAtI M q b (A.add K (unitLength3459 A P r)) srcT srcI s) Z
 hHead:leP A h (sc M (A.add K (unitLength3459 A P r)))
 hHeadBit:(M).bit (inputAtI M q b (A.add K (unitLength3459 A P r)) srcT srcI h) Z
 hInput:inputSymbolI M (A.add K (unitLength3459 A P r)) h sa U0
 hRead0:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 0) w0 Z
 hRead1:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 1) w1 Z
 hRead2:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 2) w2 Z
 hRead3:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 3) w3 Z
 hRead4:readI M q b (A.add K (unitLength3459 A P r)) srcT srcI (num M 4) w4 Z
 hSide:VirtualSide3444 A (A.add K (unitLength3459 A P r)) h side.val
 hQuery:∀p,V (num M 1) p=ClearV A P mx K U (A.succ r) (unitLength3459 A P r) B (num M 1) p
 hGrid:GridMatches3452 A P q b (A.add K (unitLength3459 A P r)) srcT srcT Z (A.succ srcT) (V (num M 0))
 hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add call elapsed)
    (coreOrdinal3468 A P q (scanRowI M s sa w0 w1 w2 w3 w4) side.val 26 0)
    (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V
 hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add call elapsed) r) W

-- The local macro provider only needs to deliver the concrete packet
-- above. Actual sign/last movement, arbitrary scratch cleanup, all
-- query-return branches, and literal emitted zero are proved rather
-- than part of that packet.
include P in
theorem finishMacroReply3513(q b E0 R0 n T call e W F mx K U r B U0 srcT srcI Z emax cmax rawmax other:A.α)
 (ans:Bool)(ctx:CoreCtx3452 A P q b E0 R0 n T e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) srcT A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans))
 (packet:FinishMacro3513 A P q b n T call W mx K U r B U0 srcT srcI Z emax)
 (hc:leP A (A.succ srcT) cmax)(hraw:leP A (A.add K (unitLength3459 A P r)) rawmax)
 (hr:leP A (A.succ r) mx)(hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hout:leP A r T)
 (horizon:leP A (A.add call (endCap3497 A P emax cmax rawmax)) T)
 (hBudget:leP A (A.add (endCap3497 A P emax cmax rawmax) (flipElapsed3479 A P K (A.succ r))) other):
 CoreReplyPost3497 A P q n T call W F mx K U B U0 r E0 other:=by
 have hc0:=finishCapBound3497 A P packet.elapsed (A.succ srcT) K (unitLength3459 A P r)
   emax cmax rawmax packet.hElapsed hc hraw
 have hEnd:=le_trans A C _ _ _ (add_mono_left A C _ _ call hc0) horizon
 have hCost:if ans then leP A (finishBudget3497 A P packet.elapsed (A.succ srcT) K (unitLength3459 A P r)) other else
     leP A (A.add (finishBudget3497 A P packet.elapsed (A.succ srcT) K (unitLength3459 A P r)) (flipElapsed3479 A P K (A.succ r))) other:=by
   cases ans
   · exact le_trans A C _ _ _ (addMono3479 A P _ _ _ _ hc0 (le_refl A C _)) hBudget
   · exact le_trans A C _ _ _ hc0 (le_trans A C _ _ _ (add_ge_left A _ _) hBudget)
 exact exactTerminalReply3497 A P q b E0 R0 n T call packet.elapsed e W F mx K U r B U0
   srcT srcI Z packet.s packet.h packet.sa packet.w0 packet.w1 packet.w2 packet.w3 packet.w4 (A.succ srcT) other
   packet.side ans packet.V ctx hrec packet.hPred packet.hState packet.hStateBit packet.hHead packet.hHeadBit packet.hInput
   packet.hRead0 packet.hRead1 packet.hRead2 packet.hRead3 packet.hRead4 packet.hSide hr hcat packet.hQuery packet.hGrid
   packet.hFrame hout packet.hOut hEnd hCost

#print axioms finishMacroReply3513
end ATG.PAResearch.A3513
