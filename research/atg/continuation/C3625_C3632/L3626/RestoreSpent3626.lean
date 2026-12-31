import MeasureFind3618
import PhaseTableTransfer3362
namespace ATG.PAResearch.L3626
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
open Arithmetic (feval teval)

open ATG.PAResearch.L3618 ATG.PAResearch.L3554


include P in
theorem restoreFromSpent3626(raw:List Bool)(q b:Nat)(hq:19≤q)
 (n T start W F total:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hForward:StdRestore3362 raw q b)(hBack:StdBack3362 raw q b)
 (hEnd:leP A (A.succ (A.add (A.succ (A.add start total)) total)) T)
 (hSize:leP A (sc M total) T)
 (hState:(M).bit (stateAtI M (N q) (N b) n T start (N 15)) W)
 (hHead:(M).bit (headAtI M (N q) (N b) n T start (N 4) (sc M A.zero)) W)
 (hCap:CapTape3522 A P (N q) (N b) n T start W total A.zero):
 let row:=A.succ (A.add (A.succ (A.add start total)) total)
 (M).bit (stateAtI M (N q) (N b) n T row (N 19)) W∧
 (M).bit (headAtI M (N q) (N b) n T row (N 4) (M).one) W∧
 ATG.PAResearch.L3354.Restored3354 A P (N q) (N b) n T row total W:=by
 have hBase:RestoreCore3346 A P A.zero total (N q) (N b) n T start W:=by
   unfold RestoreCore3346
   rw [(C).add0]
   refine ⟨hState,by rw [←scEq3005 A P];exact hHead,?_,?_,?_,?_⟩
   · intro p hp;exact False.elim (lt_not_le A C _ _ hp (zero_le A C _))
   · intro p _ hp
     have h0:ltP A A.zero (A.succ p):=succ_pos A C p
     have hB:leP A (A.succ p) total:=(succ_le_lt A C _ _).mpr hp
     have hTr:pairAtI M W (cellAtI M (N q) (N b) n T start (N 4) (A.succ p)) (N 0):=(hCap.2.2 _ h0 hB).2 h0
     exact (((payloadPair3506 A P W (cellAtI M (N q) (N b) n T start (N 4) (A.succ p)) false).mp hTr).1)
   · exact pairTwoBits3410 A P _ _ hCap.1
   · rw [←scEq3005 A P];exact pairTwoBits3410 A P _ _ hCap.2.1
 have hS:leP A (A.succ total) T:=by rwa [←scEq3005 A P]
 exact embeddedFullRestore3362 A P raw q b hq total n T start W F hTrace hForward hBack hEnd hS hBase
#print axioms restoreFromSpent3626
end ATG.PAResearch.L3626
