import AdvanceFull3530
import Grow3506
import TailSegment3514
import WidthSegment3514
namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3506 ATG.PAResearch.L3514 ATG.PAResearch.L3418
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

-- Complete actual next-width candidate envelope: from all-one old
-- width w<n to successor zero word width w+1 and state8 in w+3 rows.
-- Actual measured-width tape is preserved and width head advances
-- exactly one slot; spare tail blank invariant survives.
include P in
theorem growWidthFull3538(raw:List Bool)(q b:Nat)(hq:35<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (sc M (sc M (A.add start width))) T)
 (hWidth:leP A (sc M (A.succ width)) T)(hip:leP A ip (sc M n))
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hAdvance:GrowWidth3498 A P x width n)
 (hWH:(M).bit (headAtI M (num M q) (num M b) n T start V width) W)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hMeasured:Measured3394 A P (num M q) (num M b) n T start n W)
 (hMeasureBound:leP A (sc M n) T)
 (hOne:StdCarryOne3506 raw q b)(hE1:StdWidthEcho3514 raw q b 22 1)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) (num M 8)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) J (sc M (A.succ width))) W∧
 WitnessTape3434 A P (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) W (A.succ x) (A.succ width)∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) V (sc M width)) W∧
 Measured3394 A P (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) n W∧
 BlankTail3514 A P (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) W (A.succ width):=by
 let i:=A.add start width
 have hi1:ltP A (sc M i) T:=lt_le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hEnd)
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi1)
 have hOld:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 have hCarry:=carryAll3506 A P raw q b (by omega) n T start ip W F x width width hTrace (lt_le A _ _ hi) hOld hip
   (le_refl A C _) hAdvance.2.1 hBase hOne
 have hWidth1:=carryWidthStable3514 A P raw q b (by omega) n T start ip W F x width width hTrace
  (lt_le A _ _ hi) hOld hip (le_refl A C _) hAdvance.2.1 hBase hWH hOne hE1
 have hBlank1:=carryBlank3514 A P raw q b (by omega) n T start ip W F x width width hTrace
  (lt_le A _ _ hi) hOld hip (le_refl A C _) hAdvance.2.1 hBase hBlank hOne
 have hMeas1:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hWidth1.2 hMeasured
 obtain ⟨hOver,hWH2,hWidth2⟩:=overflowMarker3506 A P raw q b (by omega) n T i ip W F x width hTrace hi hOld hip hCarry hWidth1.1 hWidthTable hOverflow
 have hMeas2:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hWidth2 hMeas1
 have hBlank2:BlankTail3514 A P (num M q) (num M b) n T (sc M i) W width:=by
  intro p hP hp
  have hEq:=hOver.2.2.2 p hp
  exact (pairTransport3245 A P W W _ _ _ hEq.1 hEq.2).mp (hBlank1 p hP hp)
 have hLeft:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J A.zero) (num M 2):=
  (pairTransport3245 A P W W _ _ _ (hOver.2.2.2 A.zero (zero_le A C _)).1 (hOver.2.2.2 A.zero (zero_le A C _)).2).mp hCarry.2.2.2.1
 have hRight:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M width)) (num M 2):=
  (pairTransport3245 A P W W _ _ _ (hOver.2.2.2 (sc M width) hOld).1 (hOver.2.2.2 (sc M width) hOld).2).mp hCarry.2.2.2.2.1
 have hBlankCell:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M (A.succ width))) (num M 0):=
  hBlank2 _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) hWidth
 have hZeros:∀p,ltP A p width→pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M p)) (num M 0):=by
  intro p hp
  have hb:leP A (sc M p) T:=by
   rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
      (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hOld)
  have hE:=hOver.2.2.2 (sc M p) hb
  exact (pairTransport3245 A P W W _ _ _ hE.1 hE.2).mp (carryAllZero3506 A P _ _ _ _ _ _ _ _ _ hCarry p hp)
 obtain ⟨hs,hin,hh,hTape⟩:=growWidth3506 A P raw q b hq n T (sc M i) ip W F x width hTrace hEnd hip hWidth hAdvance
  hOver.1 hOver.2.1 hOver.2.2.1 hWH2 hMeas2 hLeft hRight hBlankCell hZeros hGrow
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hWR:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) V (sc M width)) (num M 1):=by
  have h:=hMeas2.1 width hAdvance.1
  rw [scEq3005 A P width];exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,h.1,h.2⟩)
 have hm:moveI M (sc M width) (sc M (A.succ width)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P width]⟩)
 have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs35,_,hh35,_,_,hKeep⟩:=widthStep3426 A P raw q b 28 a 2 1 35 0 2 1 (by omega) (by omega)
  n T (sc M i) ip ip (sc M width) (sc M (A.succ width)) (sc M width) W F hTrace hi1 hOld hip hOver.1 hOver.2.1
  hSym hOver.2.2.1 hRight hOld hWH2 hWR (hGrow.1 a ha) hm hIM
 obtain ⟨hWH3,hWidth3⟩:=widthEcho3514 A P raw q b 28 2 (by omega) n T (sc M i) (sc M width) (sc M width) W F
   hTrace hi1 hOld hOver.1 hWH2 hOver.2.2.1 hRight hOld hE28
 have hMeas3:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hWidth3 hMeas2
 have hNe:sc M (A.succ width)≠sc M width:=fun h=>((strictPA3085 A P _ _).mpr (lt_self_succ A C width)).2 (scInject3506 A P _ _ h).symm
 have hEq:=hKeep _ hWidth hNe
 have hBlank35:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M (sc M i)) J (sc M (A.succ width))) (num M 0):=
  (pairTransport3245 A P W W _ _ _ hEq.1 hEq.2).mp hBlankCell
 obtain ⟨hWH4,hWidth4⟩:=widthEcho3514 A P raw q b 35 0 (by omega) n T (sc M (sc M i)) (sc M width) (sc M (A.succ width)) W F
   hTrace hEnd hOld hs35 hWH3 hh35 hBlank35 hWidth hE35
 have hMeas4:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hWidth4 hMeas3
 refine ⟨hs,hin,hh,hTape,hWH4,hMeas4,?_⟩
 intro p hP hp
 have hLt:ltP A (sc M width) (sc M (A.succ width)):=by simp only [scEq3005 A P];exact lt_self_succ A C _
 have hP':ltP A (sc M width) p:=lt_trans A C _ _ _ hLt hP
 have hN:p≠sc M width:=fun he=>lt_irrefl A C _ (he ▸ hP')
 have hN':p≠sc M (A.succ width):=fun he=>lt_irrefl A C _ (he ▸ hP)
 have hKB:=hKeep p hp hN
 have hK2:=tailRow3514 A P raw q b n T (sc M (sc M i)) W F (num M 35) (sc M (A.succ width)) p hTrace hEnd
  (numLt3362 A P 35 q hq) hs35 hWidth hp hN' hh35
 exact (pairTransport3245 A P W W _ _ _ hK2.1 hK2.2).mp ((pairTransport3245 A P W W _ _ _ hKB.1 hKB.2).mp (hBlank2 p hP' hp))

#print axioms growWidthFull3538
end ATG.PAResearch.L3538
