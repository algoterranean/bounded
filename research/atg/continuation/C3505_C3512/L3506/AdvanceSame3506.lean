import RightAll3506
namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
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

-- Fully checked same-width advance from actual carry state to
-- consume_start. Exactly width+1 physical transitions.
include P in
theorem sameWidthAdvance3506(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hAdvance:CarryWithin3498 A P x width)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M (A.add start width)) (num M 8)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M (A.add start width)) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M (A.add start width)) J (sc M width)) W∧
 WitnessTape3434 A P (num M q) (num M b) n T (sc M (A.add start width)) W (A.succ x) width:=by
 obtain ⟨_,cut,hcut,hones,hz,hNew,hLow,hHigh⟩:=hAdvance
 have hCut:leP A cut width:=lt_le A _ _ hcut
 have hi:ltP A (A.add start cut) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hcut) hEnd
 have hFrame:=carryAll3506 A P raw q b (by omega) n T start ip W F x width cut hTrace
  (lt_le A _ _ hi) hWidth hip hCut hones hBase hOne
 obtain ⟨hs,hin,hh,ht⟩:=carryPivot3506 A P raw q b hq n T (A.add start cut) ip W F x width cut hTrace
  hi hWidth hip hcut hz hNew hLow hHigh hFrame hZero
 obtain ⟨L,hL⟩:leP A (A.succ cut) width:=(succ_le_lt A C _ _).mpr hcut
 have hL':A.add (sc M (A.succ cut)) L=sc M width:=by
  rw [scEq3005 A P,scEq3005 A P,succ_add A C,hL]
 have hRow:A.add (sc M (A.add start cut)) L=A.add start width:=by
  rw [shiftedSucc2989 A P,add_assoc A C,hL]
 have hPos:ltP A A.zero (sc M (A.succ cut)):=by
  rw [scEq3005 A P]
  exact le_lt_trans A C _ _ _ (zero_le A C _) (lt_self_succ A C _)
 have hEcho:EchoFrame3426 A P (num M q) (num M b) n T (sc M (A.add start cut)) (sc M (A.add start cut)) W
    (num M 27) ip (sc M (A.succ cut)):=⟨hs,hin,hh,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hRun:=rightAll3506 A P raw q b hq n T (sc M (A.add start cut)) ip W F (A.succ x) width (sc M (A.succ cut)) L
  hTrace (hRow.symm ▸ lt_le A _ _ hEnd) hWidth hip hL' hPos ht hEcho hRight
 rw [hRow] at hRun
 have hFinal:=rightExit3506 A P raw q b hq n T (sc M (A.add start cut)) (A.add start width) ip W F (A.succ x) width
  hTrace hEnd hWidth hip ht hRun hRight
 refine ⟨hFinal.1,hFinal.2.1,hFinal.2.2.1,?_⟩
 have hTrans(p:A.α)(hp:leP A p T)(tr:A.α):
  pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M (A.add start cut)) J p) tr→
  pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M (A.add start width)) J p) tr:=
   (pairTransport3245 A P W W _ _ _ (hFinal.2.2.2 p hp).1 (hFinal.2.2.2 p hp).2).mp
 refine ⟨hTrans _ (zero_le A C _) _ ht.1,hTrans _ hWidth _ ht.2.1,fun p hp=>?_⟩
 have hBound:leP A (sc M p) T:=by
   rw [scEq3005 A P] at hWidth ⊢
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hWidth)
 exact ⟨fun h=>hTrans _ hBound _ ((ht.2.2 p hp).1 h),fun h=>hTrans _ hBound _ ((ht.2.2 p hp).2 h)⟩

#print axioms sameWidthAdvance3506
end ATG.PAResearch.L3506
