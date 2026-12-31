import AdvanceSame3506
import RightWidth3514
import TailSegment3514
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3506 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

local notation "V" => num M 3

-- Complete actual same-width candidate advance keeps both measured
-- tape and width cursor unchanged, and preserves unused blank tail.
-- Every earlier frame is produced by prior actual phase induction.
include P in
theorem sameWidthOther3530(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hAdvance:CarryWithin3498 A P x width)
 (hWH:(M).bit (headAtI M (num M q) (num M b) n T start V width) W)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr):
 WidthStable3514 A P (num M q) (num M b) n T start (sc M (A.add start width)) W width∧
 BlankTail3514 A P (num M q) (num M b) n T (sc M (A.add start width)) W width:=by
 obtain ⟨_,cut,hcut,hones,hz,hNew,hLow,hHigh⟩:=hAdvance
 have hCut:leP A cut width:=lt_le A _ _ hcut
 have hi:ltP A (A.add start cut) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hcut) hEnd
 have hw:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 have hCutHead:leP A (sc M cut) T:=by
  rw [scEq3005 A P]
  exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hcut) hw
 have hFrame:=carryAll3506 A P raw q b (by omega) n T start ip W F x width cut hTrace
  (lt_le A _ _ hi) hWidth hip hCut hones hBase hOne
 have hWidth1:=carryWidthStable3514 A P raw q b (by omega) n T start ip W F x width cut hTrace
  (lt_le A _ _ hi) hWidth hip hCut hones hBase hWH hOne hE1
 have hBlank1:=carryBlank3514 A P raw q b (by omega) n T start ip W F x width cut hTrace
  (lt_le A _ _ hi) hWidth hip hCut hones hBase hBlank hOne
 obtain ⟨hWH2,hWidth2⟩:=widthEcho3514 A P raw q b 22 0 (by omega) n T (A.add start cut) width (sc M cut) W F
  hTrace hi hw hFrame.1 hWidth1.1 hFrame.2.2.1 (carryZero3506 A P _ _ _ _ _ _ _ _ _ _ hFrame hcut hz) hCutHead hE0
 obtain ⟨hs,hin,hh,ht⟩:=carryPivot3506 A P raw q b hq n T (A.add start cut) ip W F x width cut hTrace
  hi hWidth hip hcut hz hNew hLow hHigh hFrame hZero
 have hBlank2:BlankTail3514 A P (num M q) (num M b) n T (sc M (A.add start cut)) W width:=by
  intro p hP hp
  have he:p≠sc M cut:=by
   intro he
   have hBad:ltP A (sc M width) (sc M cut):=he ▸ hP
   have hLe:leP A (sc M cut) (sc M width):=by
    simp only [scEq3005 A P]
    exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hcut) (lt_le A _ _ (lt_self_succ A C _))
   exact lt_irrefl A C _ (lt_le_trans A C _ _ _ hBad hLe)
  have hEq:=tailRow3514 A P raw q b n T (A.add start cut) W F (num M 22) (sc M cut) p hTrace hi
    (numLt3362 A P 22 q (by omega)) hFrame.1 hCutHead hp he hFrame.2.2.1
  exact (pairTransport3245 A P W W _ _ _ hEq.1 hEq.2).mp (hBlank1 p hP hp)
 obtain ⟨L,hL⟩:leP A (A.succ cut) width:=(succ_le_lt A C _ _).mpr hcut
 have hL':A.add (sc M (A.succ cut)) L=sc M width:=by
  rw [scEq3005 A P,scEq3005 A P,succ_add A C,hL]
 have hRow:A.add (sc M (A.add start cut)) L=A.add start width:=by
  rw [shiftedSucc2989 A P,add_assoc A C,hL]
 have hPos:ltP A A.zero (sc M (A.succ cut)):=by
  rw [scEq3005 A P];exact le_lt_trans A C _ _ _ (zero_le A C _) (lt_self_succ A C _)
 have hEcho:EchoFrame3426 A P (num M q) (num M b) n T (sc M (A.add start cut)) (sc M (A.add start cut)) W
    (num M 27) ip (sc M (A.succ cut)):=⟨hs,hin,hh,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hRun:=rightAll3506 A P raw q b hq n T (sc M (A.add start cut)) ip W F (A.succ x) width (sc M (A.succ cut)) L
  hTrace (hRow.symm ▸ lt_le A _ _ hEnd) hWidth hip hL' hPos ht hEcho hRight
 have hWidth3:=rightWidth3514 A P raw q b hq n T (sc M (A.add start cut)) ip W F (A.succ x) width (sc M (A.succ cut)) L width
  hTrace (hRow.symm ▸ lt_le A _ _ hEnd) hWidth hip hL' hPos hw ht hEcho hWH2 hRight (fun t ht=>hER t (by omega))
 rw [hRow] at hRun hWidth3
 have hEq:=hRun.2.2.2 (sc M width) hWidth
 have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T (A.add start width) J (sc M width)) (num M 2):=
  (pairTransport3245 A P W W _ _ _ hEq.1 hEq.2).mp ht.2.1
 obtain ⟨hWH4,hWidth4⟩:=widthEcho3514 A P raw q b 27 2 hq n T (A.add start width) width (sc M width) W F
  hTrace hEnd hw hRun.1 hWidth3.1 hRun.2.2.1 hRead hWidth (hER 2 (by decide))
 have hFinal:=rightExit3506 A P raw q b hq n T (sc M (A.add start cut)) (A.add start width) ip W F (A.succ x) width
  hTrace hEnd hWidth hip ht hRun hRight
 refine ⟨⟨hWH4,fun p hp=>⟨(((hWidth1.2 p hp).1.trans (hWidth2 p hp).1).trans (hWidth3.2 p hp).1).trans (hWidth4 p hp).1,
   (((hWidth1.2 p hp).2.trans (hWidth2 p hp).2).trans (hWidth3.2 p hp).2).trans (hWidth4 p hp).2⟩⟩,?_⟩
 intro p hP hp
 have hEq:=hFinal.2.2.2 p hp
 exact (pairTransport3245 A P W W _ _ _ hEq.1 hEq.2).mp (hBlank2 p hP hp)

#print axioms sameWidthOther3530
end ATG.PAResearch.L3530
