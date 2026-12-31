import QuietTapeSegment3538
import PaidTest3530
namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3514 ATG.PAResearch.L3490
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
local notation "J" => num M 4

-- Four physically relevant tapes: flag0, candidate2, width3, cap4.
-- The flag, width and cap heads stay; candidate head may traverse.
def TestQuietCert3538(raw:List Bool)(q b:Nat)(states:List Nat):Prop:=
 (∀s∈states,s<q)∧StdTestDest3514 raw q b states [22,q]∧
 (∀s∈states,StdQuietTape3538 raw q b s 0 true)∧
 (∀s∈states,StdQuietTape3538 raw q b s 2 false)∧
 (∀s∈states,StdQuietTape3538 raw q b s 3 true)∧
 (∀s∈states,StdQuietTape3538 raw q b s 4 true)

-- Actual historical post-seal scanner first exit, given a later exit
-- within the same genuine history and horizon. Width, cap and flag
-- heads/entire cells are preserved; also all candidate cells.
-- This is independent of any assumed intermediate states or frames.
include P in
theorem firstExitEnvelope3538(raw:List Bool)(q b:Nat)(states:List Nat)
 (n T start L W F fh ch wh caph:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)
 (hf:leP A fh T)(hc:leP A ch T)(hw:leP A wh T)(hp:leP A caph T)
 (hBase:StateIn3514 A P (num M q) (num M b) n T start W states)
 (hExit:StateIn3514 A P (num M q) (num M b) n T (A.add start L) W [22,q])
 (hFlagHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 0) fh) W)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 3) wh) W)
 (hCapHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 4) caph) W)
 (hCert:TestQuietCert3538 raw q b states):
 ∃k,leP A k L∧StateIn3514 A P (num M q) (num M b) n T (A.add start k) W [22,q]∧
 (∀j,ltP A j k→¬StateIn3514 A P (num M q) (num M b) n T (A.add start j) W [22,q])∧
 QuietFrame3538 A P (num M q) (num M b) n T start (A.add start k) W fh 0 true∧
 QuietFrame3538 A P (num M q) (num M b) n T start (A.add start k) W ch 2 false∧
 QuietFrame3538 A P (num M q) (num M b) n T start (A.add start k) W wh 3 true∧
 QuietFrame3538 A P (num M q) (num M b) n T start (A.add start k) W caph 4 true:=by
 obtain ⟨k,hk,hX,hPre⟩:=leastExit3538 A P _ _ _ _ start W L [22,q] hExit
 have hBound:leP A (A.add start k) T:=by
  obtain ⟨d,hd⟩:=hk
  exact le_trans A C _ _ _ (show leP A (A.add start k) (A.add start L) from ⟨d,by rw [add_assoc A C,hd]⟩) hEnd
 obtain ⟨hStates,hDest,h0,h2,h3,h4⟩:=hCert
 exact ⟨k,hk,hX,hPre,
  quietFirstExit3538 A P raw q b 0 true (by decide) states [22,q] n T start k W F fh hTrace hBound hf hStates hPre hBase
   (fun _=>hFlagHead) hDest h0,
  quietFirstExit3538 A P raw q b 2 false (by decide) states [22,q] n T start k W F ch hTrace hBound hc hStates hPre hBase
   (fun h=>False.elim (by cases h)) hDest h2,
  quietFirstExit3538 A P raw q b 3 true (by decide) states [22,q] n T start k W F wh hTrace hBound hw hStates hPre hBase
   (fun _=>hWidthHead) hDest h3,
  quietFirstExit3538 A P raw q b 4 true (by decide) states [22,q] n T start k W F caph hTrace hBound hp hStates hPre hBase
   (fun _=>hCapHead) hDest h4⟩

#print axioms firstExitEnvelope3538
end ATG.PAResearch.L3538
