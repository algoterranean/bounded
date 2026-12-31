import Cleanup21_3642
import MeasuredTail3642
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

open ATG.PAResearch.L3354 ATG.PAResearch.L3346 ATG.PAResearch.L3626 ATG.PAResearch.L3634 ATG.PAResearch.L3554 ATG.PAResearch.L3618

include P in
theorem spentCleanup21_3642(raw:List Bool)(q b:Nat)(hq:21<q)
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
 (hQ9m:StdQuietTape3538 raw q b 9 3 false)
 (hForward:StdRestore3362 raw q b)(hBackMeta:StdBack3362 raw q b)
 (hQ2:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s 2 true)
 (hQ3:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s 3 true)
 (hQ0:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s 0 true)
 (hRewind:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0)
 (hExit:StdVerifyRow3410 raw q b 19 0 0 21 0 1 1)
 (hI2:StdQuietTape3538 raw q b 19 2 true)(hI3:StdQuietTape3538 raw q b 19 3 true)
 (hI4:StdQuietTape3538 raw q b 19 4 true)(hI0:StdQuietTape3538 raw q b 19 0 true)
 (hEnd:let r7:=sc M row;let r9:=sc M (A.add r7 width);let r11:=sc M (A.add r9 width)
   let r15:=sc M (A.add (sc M (A.add r11 n)) n)
   let r19:=A.succ (A.add (A.succ (A.add r15 total)) total)
   ltP A (A.add r19 (sc M n)) T):
 let r7:=sc M row;let r9:=sc M (A.add r7 width);let r11:=sc M (A.add r9 width)
 let r15:=sc M (A.add (sc M (A.add r11 n)) n)
 let r19:=A.succ (A.add (A.succ (A.add r15 total)) total)
 ∃k,leP A k (sc M n)∧Cleanup21Frame3642 A P (N q) (N b) n T (sc M (A.add r19 k)) W fh total∧
   ∀p,leP A p T→ltP A (sc M n) p→MeasureTailEq3634 A P (N q) (N b) n T row (sc M (A.add r19 k)) W p:=by
 let r7:=sc M row
 let r9:=sc M (A.add r7 width)
 let r11:=sc M (A.add r9 width)
 let r15:=sc M (A.add (sc M (A.add r11 n)) n)
 let r19:=A.succ (A.add (A.succ (A.add r15 total)) total)
 have h19:ltP A r19 T:=le_lt_trans A C _ _ _ (add_ge_left A _ _) hEnd
 have h15:leP A r15 r19:=by
   dsimp [r19]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))))
 have hE:ltP A (A.add (sc M (A.add r11 n)) n) T:=lt_trans A C _ _ _
   (by change ltP A (A.add (sc M (A.add r11 n)) n) (sc M (A.add (sc M (A.add r11 n)) n)); rw [scEq3005 A P (A.add (sc M (A.add r11 n)) n)];exact lt_self_succ A C _)
   (le_lt_trans A C _ _ _ h15 h19)
 have hF:=spentCleanup15_3634 A P raw q b (by omega) n T row W F x width ip fh total
   hTrace hWidth hip hn hf hc hSt hInput hCandHead hCand hBlank hMeasHead hMeas hCapHead hCap hFlag
   hCandEntry hCapEntry hClear hClearExit hFind hFindExit hWipe hRight hBack hLeft
   hQ5m hQ5f hQ7m hQ7c hQ7f hQ9w hQ9c hQ9f hQ15w hQ15c hQ15f hE
 obtain ⟨k,hk,hR,hQuiet⟩:=cleanup15To21_3642 A P raw q b hq n T r15 W F x ip fh total
   hTrace hn hc hf hF hForward hBackMeta hQ2 hQ3 hQ0 hRewind hExit hI2 hI3 hI4 hI0 hEnd
 refine ⟨k,hk,hR,?_⟩
 intro p hp hP
 have hT:=spentMeasureTail15_3642 A P raw q b (by omega) n T row W F x width ip fh total
   hTrace hWidth hip hn hf hc hSt hInput hCandHead hCand hBlank hMeasHead hMeas hCapHead hCap hFlag
   hCandEntry hCapEntry hClear hClearExit hFind hFindExit hWipe hRight hBack hLeft
   hQ5m hQ5f hQ7m hQ7c hQ7f hQ9w hQ9c hQ9f hQ15w hQ15c hQ15f hQ9m hE p hp hP
 exact ⟨hT.1.trans (hQuiet p hp).1,hT.2.trans (hQuiet p hp).2⟩
#print axioms spentCleanup21_3642
end ATG.PAResearch.L3642
