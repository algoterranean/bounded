import CapSpent3634
import CleanupCoverage3634
namespace ATG.PAResearch.L3634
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

open ATG.PAResearch.L3618 ATG.PAResearch.L3626 ATG.PAResearch.L3554

def Cleanup15Frame3634(q b n T r W ip fh total:A.α):Prop:=
 (M).bit (stateAtI M q b n T r (N 15)) W∧
 (M).bit (inputAtI M q b n T r ip) W∧
 (M).bit (headAtI M q b n T r (N 2) A.zero) W∧
 (∀p,leP A p T→pairAtI M W (cellAtI M q b n T r (N 2) p) (N 0))∧
 (M).bit (headAtI M q b n T r (N 3) A.zero) W∧
 pairAtI M W (cellAtI M q b n T r (N 3) A.zero) (N 2)∧
 (∀p,ltP A p (sc M n)→pairAtI M W (cellAtI M q b n T r (N 3) (sc M p)) (N 0))∧
 (M).bit (headAtI M q b n T r (N 4) (sc M A.zero)) W∧
 CapTape3522 A P q b n T r W total A.zero∧
 FlagZero3530 A P q b n T r W fh

-- Exact endpoint of actual cleanup, same W and original spent frame.
include P in
theorem spentCleanup15_3634(raw:List Bool)(q b:Nat)(hq:15<q)
 (n T row W F x width ip fh total:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hWidth:leP A width n)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)(hf:leP A fh T)(hc:leP A (sc M total) T)
 (hSt:(M).bit (stateAtI M (N q) (N b) n T row (N 5)) W)
 (hInput:(M).bit (inputAtI M (N q) (N b) n T row ip) W)
 (hCandHead:(M).bit (headAtI M (N q) (N b) n T row (N 2) (sc M width)) W)
 (hCand:WitnessTape3434 A P (N q) (N b) n T row W x width)
 (hBlank:BlankTail3514 A P (N q) (N b) n T row W width)
 (hMeasHead:(M).bit (headAtI M (N q) (N b) n T row (N 3) width) W)
 (hMeas:Measured3394 A P (N q) (N b) n T row n W)
 (hCapHead:(M).bit (headAtI M (N q) (N b) n T row (N 4) A.zero) W)
 (hCap:CapTape3522 A P (N q) (N b) n T row W total A.zero)
 (hFlag:FlagZero3530 A P (N q) (N b) n T row W fh)
 (hCandEntry:∀a:Nat,a≤3→StdFlagCandidateRow3610 raw q b 5 a 2 0 7 0 0 1)
 (hCapEntry:∀a:Nat,a≤3→StdFlagCapRow3634 raw q b 5 a 2 0 7 2 2 1)
 (hClear:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1)
 (hClearExit:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 7 a 2 9 0 1 1)
 (hFind:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1)
 (hFindExit:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 2 11 2 2 1)
 (hWipe:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (hRight:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1)
 (hBack:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 0 13 0 0 1)
 (hLeft:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 2 15 2 1 1)
 (hQ5m:StdQuietTape3538 raw q b 5 3 true)(hQ5f:StdQuietTape3538 raw q b 5 0 true)
 (hQ7m:StdQuietTape3538 raw q b 7 3 true)(hQ7c:StdQuietTape3538 raw q b 7 4 true)(hQ7f:StdQuietTape3538 raw q b 7 0 true)
 (hQ9w:StdQuietTape3538 raw q b 9 2 true)(hQ9c:StdQuietTape3538 raw q b 9 4 true)(hQ9f:StdQuietTape3538 raw q b 9 0 true)
 (hQ15w:∀s∈([11,13]:List Nat),StdQuietTape3538 raw q b s 2 true)
 (hQ15c:∀s∈([11,13]:List Nat),StdQuietTape3538 raw q b s 4 true)
 (hQ15f:∀s∈([11,13]:List Nat),StdQuietTape3538 raw q b s 0 true)
 (hEnd:let r7:=sc M row;let r9:=sc M (A.add r7 width);let r11:=sc M (A.add r9 width)
   ltP A (A.add (sc M (A.add r11 n)) n) T):
 let r7:=sc M row;let r9:=sc M (A.add r7 width);let r11:=sc M (A.add r9 width)
 let r15:=sc M (A.add (sc M (A.add r11 n)) n)
 Cleanup15Frame3634 A P (N q) (N b) n T r15 W ip fh total:=by
 let r7:=sc M row
 let r9:=sc M (A.add r7 width)
 let r11:=sc M (A.add r9 width)
 let r15:=sc M (A.add (sc M (A.add r11 n)) n)
 change ltP A (A.add (sc M (A.add r11 n)) n) T at hEnd
 have hLt (u v:A.α):ltP A u (sc M (A.add u v)):=by
   apply le_lt_trans A C _ _ _ (add_ge_left A _ _)
   rw [scEq3005 A P];exact lt_self_succ A C _
 have h11:ltP A r11 T:=lt_trans A C _ _ _ (hLt r11 n) (le_lt_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have h9:ltP A r9 T:=lt_trans A C _ _ _ (hLt r9 width) h11
 have h7:ltP A r7 T:=lt_trans A C _ _ _ (hLt r7 width) h9
 have h5:ltP A row T:=lt_trans A C _ _ _ (by rw [show r7=sc M row from rfl,scEq3005 A P];exact lt_self_succ A C _) h7
 have hE7:ltP A (A.add r7 width) T:=lt_trans A C _ _ _ (by rw [show r9=sc M (A.add r7 width) from rfl,scEq3005 A P];exact lt_self_succ A C _) h9
 have hE9:ltP A (A.add r9 width) T:=lt_trans A C _ _ _ (by rw [show r11=sc M (A.add r9 width) from rfl,scEq3005 A P];exact lt_self_succ A C _) h11
 have hW:leP A width T:=le_trans A C _ _ _ hWidth (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hn)
 have hSW:leP A (sc M width) T:=by
   simp only [scEq3005 A P] at hn ⊢
   exact le_trans A C _ _ _ (succMono3594 A P _ _ hWidth) hn
 have hOne:leP A (sc M A.zero) T:=by
   simp only [scEq3005 A P] at hc ⊢
   exact le_trans A C _ _ _ (succMono3594 A P _ _ (zero_le A C _)) hc
 have hB7:=clearCandidateEntry3610 A P raw q b (by omega) n T row W F x width ip fh hTrace h5 hip hSW hf hSt hInput hCandHead hCand hBlank hFlag hCandEntry
 have hC7:=capFromSpent3634 A P raw q b (by omega) n T row W F ip fh total hTrace h5 hip hf hc hSt hInput hCapHead hFlag hCap hCapEntry
 have qm5:=quietTapeRow3538 A P raw q b 5 3 true (by omega) (by decide) n T row W F width hTrace h5 hW hSt (fun _=>hMeasHead) hQ5m
 have qf5:=quietTapeRow3538 A P raw q b 5 0 true (by omega) (by decide) n T row W F fh hTrace h5 hf hSt (fun _=>hFlag.1) hQ5f
 have hC9:=clearCandidateAll3610 A P raw q b (by omega) n T r7 W F x width ip hTrace hE7 hip hW hB7 hClear hClearExit
 have qm7:=clearCandidateQuiet3618 A P raw q b 3 (by omega) (by decide) n T r7 W F x width ip width hTrace hE7 hip hW hB7 hClear hW (qm5.2 rfl) hQ7m
 have qc7:=clearCandidateQuiet3618 A P raw q b 4 (by omega) (by decide) n T r7 W F x width ip (sc M A.zero) hTrace hE7 hip hW hB7 hClear hOne hC7.2.2.1 hQ7c
 have qf7:=clearCandidateQuiet3618 A P raw q b 0 (by omega) (by decide) n T r7 W F x width ip fh hTrace hE7 hip hW hB7 hClear hf (qf5.2 rfl) hQ7f
 have hM9:=measuredTransport3514 A P _ _ _ _ _ _ _ hn (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qm5.1 qm7.1) hMeas
 have hF9:FindMeasure3618 A P (N q) (N b) n T r9 W width ip:=⟨hC9.1,hC9.2.1,qm7.2 rfl,hM9⟩
 have hM11:=findMeasureAll3618 A P raw q b (by omega) n T r9 W F x width ip hTrace hE9 hip hWidth hn hF9 hFind hFindExit
 have hB11:=wipeMeasureEntry3626 A P _ _ _ _ _ _ _ hM11.1 hM11.2.1 hM11.2.2.1 hM11.2.2.2
 have qw9:=findMeasureQuiet3634 A P raw q b 2 (by omega) (by decide) n T r9 W F x width ip A.zero hTrace hE9 hip hWidth hn hF9 hFind (zero_le A C _) hC9.2.2.1 hQ9w
 have qc9:=findMeasureQuiet3634 A P raw q b 4 (by omega) (by decide) n T r9 W F x width ip (sc M A.zero) hTrace hE9 hip hWidth hn hF9 hFind hOne (qc7.2 rfl) hQ9c
 have qf9:=findMeasureQuiet3634 A P raw q b 0 (by omega) (by decide) n T r9 W F x width ip fh hTrace hE9 hip hWidth hn hF9 hFind hf (qf7.2 rfl) hQ9f
 have hM15:=wipeBackAll3626 A P raw q b hq n T r11 W F x ip hTrace hEnd hip hn hB11 hWipe hRight hBack hLeft
 have qw15:=wipeBackQuiet3626 A P raw q b 2 hq (by decide) n T r11 W F x ip A.zero hTrace hEnd hip hn hB11 hWipe hRight hBack (zero_le A C _) (qw9.2 rfl) hQ15w
 have qc15:=wipeBackQuiet3626 A P raw q b 4 hq (by decide) n T r11 W F x ip (sc M A.zero) hTrace hEnd hip hn hB11 hWipe hRight hBack hOne (qc9.2 rfl) hQ15c
 have qf15:=wipeBackQuiet3626 A P raw q b 0 hq (by decide) n T r11 W F x ip fh hTrace hEnd hip hn hB11 hWipe hRight hBack hf (qf9.2 rfl) hQ15f
 refine ⟨hM15.1,hM15.2.1,qw15.2 rfl,?_,hM15.2.2.1,hM15.2.2.2.1,hM15.2.2.2.2,qc15.2 rfl,?_,⟨qf15.2 rfl,?_⟩⟩
 · exact quietBlank3634 A P _ _ _ _ _ _ _ _ (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qw9.1 qw15.1) hC9.2.2.2
 · exact quietCap3538 A P _ _ _ _ _ _ _ _ _ (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qc7.1 qc9.1) qc15.1) hc hC7.2.2.2
 · exact quietPair3538 A P _ _ _ _ _ _ _ _ _ _ (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qf5.1 qf7.1) (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qf9.1 qf15.1)) hf hFlag.2
#print axioms spentCleanup15_3634
end ATG.PAResearch.L3634
