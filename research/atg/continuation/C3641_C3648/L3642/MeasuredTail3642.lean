import SpentCleanup15_3634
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

open ATG.PAResearch.L3634
open ATG.PAResearch.L3618 ATG.PAResearch.L3626 ATG.PAResearch.L3554 ATG.PAResearch.L3538
include P in
theorem wipeBackTail3642(raw:List Bool)(q b:Nat)(hq:15<q)
 (n T start W F x ip p:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (sc M (A.add start n)) n) T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hBase:WipeMeasure3626 A P (num M q) (num M b) n T start W A.zero ip)
 (hWipe:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (hRight:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1)
 (hBack:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 0 13 0 0 1)
 (hp:leP A p T)(hP:ltP A (sc M n) p):
 MeasureTailEq3634 A P (num M q) (num M b) n T start (sc M (A.add (sc M (A.add start n)) n)) W p:=by
 let mid:=sc M (A.add start n)
 let stop:=sc M (A.add mid n)
 have hB:leP A stop T:=by
   dsimp [stop];rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
 have hL:leP A start stop:=by
   simp only [stop,mid,scEq3005 A P]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))))
 obtain ⟨L,hEq⟩:=hL
 change MeasureTailEq3634 A P (N q) (N b) n T start stop W p
 rw [←hEq]
 apply measureTailSegment3634 A P raw q b n T start L W F (sc M n) p hTrace (by rwa [hEq]) hp hP
 intro k hk
 let t:=A.add start k
 have ht:leP A start t:=add_ge_left A _ _
 have hlt:ltP A t stop:=hEq ▸ add_lt_mono_left A C _ _ start hk
 have hT:ltP A (A.add start n) T:=lt_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
   (le_lt_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 by_cases hl:ltP A t mid
 · have hd:leP A k n:=by
     have h:leP A t (A.add start n):=(lt_succ_le A C _ _).mp (by simpa only [mid,scEq3005 A P] using hl)
     exact add_le_cancel_left A C _ _ _ h
   have hM:=wipeMeasureAt3626 A P raw q b (by omega) n T start W F x ip hTrace hT hip hn hBase hWipe k hd
   have hK:leP A (sc M k) (sc M n):=by simp only [scEq3005 A P];exact succMono3594 A P _ _ hd
   exact ⟨num M 11,sc M k,numLt3362 A P 11 q (by omega),hM.1,le_trans A C _ _ _ hK hn,hK,hM.2.2.1⟩
 · obtain ⟨j,hj⟩:=not_lt_le A C _ _ hl
   have hK:leP A j n:=by
     have h:leP A t (A.add mid n):=(lt_succ_le A C _ _).mp (by simpa only [stop,scEq3005 A P] using hlt)
     rw [←hj] at h;exact add_le_cancel_left A C _ _ _ h
   have hM:=wipeMeasureAll3626 A P raw q b (by omega) n T start W F x ip hTrace hT hip hn hBase hWipe hRight
   obtain ⟨v,hv,hF⟩:=backWipedAt3626 A P raw q b hq n T mid W F x n ip hTrace hEnd hip (le_refl A C _) hn hM hBack j hK
   have hV:leP A v (sc M n):=le_trans A C _ _ _ (hv ▸ add_ge_right A C _ _) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
   change A.add mid j=A.add start k at hj
   exact ⟨num M 13,v,numLt3362 A P 13 q (by omega),hj ▸ hF.1,le_trans A C _ _ _ hV hn,hV,hj ▸ hF.2.2.1⟩
#print axioms wipeBackTail3642

include P in
theorem echoByCoverage3642(raw:List Bool)(q b j:Nat)(hj:j<5)(states:List Nat)
 (n T start r W F:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A r T)(hOrder:leP A start r)
 (hCover:∀t,leP A start t→ltP A t r→StateIn3514 A P (N q) (N b) n T t W states)
 (hLive:∀s∈states,s<q)(hQuiet:∀s∈states,StdQuietTape3538 raw q b s j false):
 QuietCells3538 A P (N q) (N b) n T start r W (N j):=by
 obtain ⟨L,hEq⟩:=hOrder
 have hRows(k:A.α)(hk:ltP A k L):∃s:Nat,s<q∧
    (M).bit (stateAtI M (N q) (N b) n T (A.add start k) (N s)) W∧StdQuietTape3538 raw q b s j false:=by
   have hlt:ltP A (A.add start k) r:=hEq ▸ (add_lt_mono_left A C _ _ start hk)
   obtain ⟨s,hs,hSt⟩:=hCover _ (add_ge_left A _ _) hlt
   exact ⟨s,hLive s hs,hSt,hQuiet s hs⟩
 have hQ:=quietTapeSegment3538 A P raw q b j false hj n T start L W F A.zero hTrace (by rwa [hEq]) (zero_le A C _) hRows (fun h=>by contradiction)
 exact hEq ▸ hQ.1

include P in
theorem findMeasureCells3642(raw:List Bool)(q b:Nat)(hq:11<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width n)(hn:leP A (sc M n) T)
 (hBase:FindMeasure3618 A P (N q) (N b) n T start W width ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1)
 (hQuiet:StdQuietTape3538 raw q b 9 3 false):
 QuietCells3538 A P (N q) (N b) n T start (sc M (A.add start width)) W (N 3):=by
 have hB:leP A (sc M (A.add start width)) T:=by
   rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
 have hL:leP A start (sc M (A.add start width)):=le_trans A C _ _ _ (add_ge_left A _ _) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 exact echoByCoverage3642 A P raw q b 3 (by decide) [9] n T start _ W F hTrace hB hL
   (findMeasureCoverage3634 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable)
   (fun s hs=>by simp at hs;subst s;omega)
   (fun s hs=>by simp at hs;subst s;exact hQuiet)
#print axioms echoByCoverage3642
#print axioms findMeasureCells3642
include P in
theorem spentMeasureTail15_3642(raw:List Bool)(q b:Nat)(hq:15<q)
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
 (hEnd:let r7:=sc M row;let r9:=sc M (A.add r7 width);let r11:=sc M (A.add r9 width)
   ltP A (A.add (sc M (A.add r11 n)) n) T)
 (p:A.α)(hp:leP A p T)(hP:ltP A (sc M n) p):
 let r7:=sc M row;let r9:=sc M (A.add r7 width);let r11:=sc M (A.add r9 width)
 let r15:=sc M (A.add (sc M (A.add r11 n)) n)
 MeasureTailEq3634 A P (N q) (N b) n T row r15 W p:=by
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
 have hB7:=clearCandidateEntry3610 A P raw q b (by omega) n T row W F x width ip fh hTrace h5 hip hSW hf hSt hInput hCandHead hCand hBlank hFlag hCandEntry
 have qm5:=quietTapeRow3538 A P raw q b 5 3 true (by omega) (by decide) n T row W F width hTrace h5 hW hSt (fun _=>hMeasHead) hQ5m
 have hC9:=clearCandidateAll3610 A P raw q b (by omega) n T r7 W F x width ip hTrace hE7 hip hW hB7 hClear hClearExit
 have qm7:=clearCandidateQuiet3618 A P raw q b 3 (by omega) (by decide) n T r7 W F x width ip width hTrace hE7 hip hW hB7 hClear hW (qm5.2 rfl) hQ7m
 have hM9:=measuredTransport3514 A P _ _ _ _ _ _ _ hn (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qm5.1 qm7.1) hMeas
 have hF9:FindMeasure3618 A P (N q) (N b) n T r9 W width ip:=⟨hC9.1,hC9.2.1,qm7.2 rfl,hM9⟩
 have hM11:=findMeasureAll3618 A P raw q b (by omega) n T r9 W F x width ip hTrace hE9 hip hWidth hn hF9 hFind hFindExit
 have hB11:=wipeMeasureEntry3626 A P _ _ _ _ _ _ _ hM11.1 hM11.2.1 hM11.2.2.1 hM11.2.2.2
 have hMCells:=findMeasureCells3642 A P raw q b (by omega) n T r9 W F x width ip hTrace hE9 hip hWidth hn hF9 hFind hQ9m
 have hTail:=wipeBackTail3642 A P raw q b hq n T r11 W F x ip p hTrace hEnd hip hn hB11 hWipe hRight hBack hp hP
 have q:=quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ (quietCellsTrans3634 A P _ _ _ _ _ _ _ _ _ qm5.1 qm7.1) hMCells
 exact ⟨(q p hp).1.trans hTail.1,(q p hp).2.trans hTail.2⟩
#print axioms spentMeasureTail15_3642
end ATG.PAResearch.L3642
