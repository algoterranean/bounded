import AdvanceEnvelope3530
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

-- Actual same-width test successor plus measured-width and spare
-- blank-cell envelope in one theorem-shaped returned test frame.
include P in
theorem sameWidthFull3530(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hAdvance:CarryWithin3498 A P x width)
 (hWH:(M).bit (headAtI M (num M q) (num M b) n T start V width) W)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hMeasured:Measured3394 A P (num M q) (num M b) n T start n W)
 (hMeasureBound:leP A (sc M n) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M (A.add start width)) (num M 8)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M (A.add start width)) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M (A.add start width)) J (sc M width)) W∧
 WitnessTape3434 A P (num M q) (num M b) n T (sc M (A.add start width)) W (A.succ x) width∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M (A.add start width)) V width) W∧
 Measured3394 A P (num M q) (num M b) n T (sc M (A.add start width)) n W∧
 BlankTail3514 A P (num M q) (num M b) n T (sc M (A.add start width)) W width:=by
 obtain ⟨hs,hi,hh,hT⟩:=sameWidthAdvance3506 A P raw q b hq n T start ip W F x width hTrace hEnd hWidth hip hBase hAdvance hOne hZero hRight
 obtain ⟨hM,hB⟩:=sameWidthOther3530 A P raw q b hq n T start ip W F x width hTrace hEnd hWidth hip hBase hAdvance hWH hBlank
  hOne hZero hRight hE1 hE0 hER
 exact ⟨hs,hi,hh,hT,hM.1,measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hM.2 hMeasured,hB⟩

#print axioms sameWidthFull3530
end ATG.PAResearch.L3530
