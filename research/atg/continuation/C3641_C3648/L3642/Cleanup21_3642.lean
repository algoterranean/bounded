import SpentCleanup15_3634
import RestoreCoverage3642
namespace ATG.PAResearch.L3642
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

open ATG.PAResearch.L3354 ATG.PAResearch.L3346 ATG.PAResearch.L3626 ATG.PAResearch.L3634 ATG.PAResearch.L3554

def Cleanup21Frame3642(q b n T row W fh total:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (N 21)) W∧
 (M).bit (inputAtI M q b n T row A.zero) W∧
 (M).bit (headAtI M q b n T row (N 2) A.zero) W∧
 (∀p,leP A p T→pairAtI M W (cellAtI M q b n T row (N 2) p) (N 0))∧
 (M).bit (headAtI M q b n T row (N 3) A.zero) W∧
 pairAtI M W (cellAtI M q b n T row (N 3) A.zero) (N 2)∧
 (∀p,ltP A p (sc M n)→pairAtI M W (cellAtI M q b n T row (N 3) (sc M p)) (N 0))∧
 (M).bit (headAtI M q b n T row (N 4) (M).one) W∧
 Restored3354 A P q b n T row total W∧
 FlagZero3530 A P q b n T row W fh

include P in
theorem cleanup15To21_3642(raw:List Bool)(q b:Nat)(hq:21<q)
 (n T start W F x ip fh total:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hn:leP A (sc M n) T)(ht:leP A (sc M total) T)(hf:leP A fh T)
 (hBase:Cleanup15Frame3634 A P (N q) (N b) n T start W ip fh total)
 (hForward:StdRestore3362 raw q b)(hBack:StdBack3362 raw q b)
 (hQ2:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s 2 true)
 (hQ3:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s 3 true)
 (hQ0:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s 0 true)
 (hRewind:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0)
 (hExit:StdVerifyRow3410 raw q b 19 0 0 21 0 1 1)
 (hI2:StdQuietTape3538 raw q b 19 2 true)(hI3:StdQuietTape3538 raw q b 19 3 true)
 (hI4:StdQuietTape3538 raw q b 19 4 true)(hI0:StdQuietTape3538 raw q b 19 0 true)
 (hEnd:ltP A (A.add (A.succ (A.add (A.succ (A.add start total)) total)) (sc M n)) T):
 let r19:=A.succ (A.add (A.succ (A.add start total)) total)
 ∃k,leP A k (sc M n)∧Cleanup21Frame3642 A P (N q) (N b) n T (sc M (A.add r19 k)) W fh total∧
   QuietCells3538 A P (N q) (N b) n T start (sc M (A.add r19 k)) W (N 3):=by
 let r19:=A.succ (A.add (A.succ (A.add start total)) total)
 have h19:leP A r19 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)
 have hSize:leP A (A.succ total) T:=by rwa [←scEq3005 A P]
 obtain ⟨hs,hi,hCH,hBlank,hMH,hMarker,hMZero,hCapHead,hCap,hFlag⟩:=hBase
 have hRestore:=spentRestoreCore3642 A P (N q) (N b) n T start W total hs hCapHead hCap
 have hR:=embeddedFullRestore3362 A P raw q b (by omega) total n T start W F hTrace hForward hBack h19 hSize hRestore
 have c19:=restoreQuiet3642 A P raw q b 2 (by omega) (by decide) n T start W F total A.zero hTrace hForward hBack h19 hSize hRestore (zero_le A C _) hCH hQ2
 have m19:=restoreQuiet3642 A P raw q b 3 (by omega) (by decide) n T start W F total A.zero hTrace hForward hBack h19 hSize hRestore (zero_le A C _) hMH hQ3
 have f19:=restoreQuiet3642 A P raw q b 0 (by omega) (by decide) n T start W F total fh hTrace hForward hBack h19 hSize hRestore hf hFlag.1 hQ0
 obtain ⟨k,hk,hu⟩:=(hTrace.shape r19 h19).2.1
 have hkB:(M).bit (inputAtI M (N q) (N b) n T r19 k) W:=(hu k hk).mpr rfl
 have hK:ltP A (A.add r19 k) T:=le_lt_trans A C _ _ _ (addMono3594 A P _ _ _ _ (le_refl A C _) hk) hEnd
 have hC0:=quietPair3538 A P _ _ _ _ _ _ _ _ _ _ c19.1 (zero_le A C _) (hBlank A.zero (zero_le A C _))
 have hI:InputBack3626 A P (N q) (N b) n T r19 W k:=⟨hR.1,hkB,c19.2 rfl,hC0⟩
 have hActual:=inputBackAll3626 A P raw q b hq n T r19 W F x k (sc M n) hTrace hK (le_refl A C _) hk hn hI hRewind hExit
 have hOne:leP A (M).one T:=by
   rw [show (M).one=A.succ A.zero from by rw [oneNum3370 A P,numSucc2973 A P 0];rfl]
   exact le_trans A C _ _ _ (succMono3594 A P _ _ (zero_le A C _)) hSize
 have c21:=inputBackQuiet3634 A P raw q b 2 hq (by decide) n T r19 W F x k (sc M n) A.zero hTrace hK (le_refl A C _) hk hn hI hRewind (zero_le A C _) (c19.2 rfl) hI2
 have m21:=inputBackQuiet3634 A P raw q b 3 hq (by decide) n T r19 W F x k (sc M n) A.zero hTrace hK (le_refl A C _) hk hn hI hRewind (zero_le A C _) (m19.2 rfl) hI3
 have d21:=inputBackQuiet3634 A P raw q b 4 hq (by decide) n T r19 W F x k (sc M n) (M).one hTrace hK (le_refl A C _) hk hn hI hRewind hOne hR.2.1 hI4
 have f21:=inputBackQuiet3634 A P raw q b 0 hq (by decide) n T r19 W F x k (sc M n) fh hTrace hK (le_refl A C _) hk hn hI hRewind hf (f19.2 rfl) hI0
 have cQ:=quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ c19.1 c21.1
 have mQ:=quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ m19.1 m21.1
 have fQ:=quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ f19.1 f21.1
 refine ⟨k,hk,⟨hActual.1,hActual.2.1,hActual.2.2.1,quietBlank3634 A P _ _ _ _ _ _ _ _ cQ hBlank,
   m21.2 rfl,quietPair3538 A P _ _ _ _ _ _ _ _ _ _ mQ (zero_le A C _) hMarker,?_,
   d21.2 rfl,restoredQuiet3642 A P _ _ _ _ _ _ _ _ d21.1 hSize hR.2.2,
   ⟨f21.2 rfl,quietPair3538 A P _ _ _ _ _ _ _ _ _ _ fQ hf hFlag.2⟩⟩,mQ⟩
 intro p hp
 have hP:leP A (sc M p) T:=by rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) hn
 exact quietPair3538 A P _ _ _ _ _ _ _ _ _ _ mQ hP (hMZero p hp)
#print axioms cleanup15To21_3642
end ATG.PAResearch.L3642
