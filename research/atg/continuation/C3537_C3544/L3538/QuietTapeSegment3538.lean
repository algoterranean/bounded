import QuietTapeSyntax3538
import TestClosure3514
import LeastFormula3490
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

include P in
theorem quietTapeSegment3538(raw:List Bool)(q b j:Nat)(stay:Bool)(hj:j<5)
 (n T start L W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(ho:leP A h T)
 (hRows:∀k,ltP A k L→∃s:Nat,s<q∧
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M s)) W∧
  StdQuietTape3538 raw q b s j stay)
 (hHead:stay=true→(M).bit (headAtI M (num M q) (num M b) n T start (num M j) h) W):
 QuietFrame3538 A P (num M q) (num M b) n T start (A.add start L) W h j stay:=by
 let ρ:=quietEnv3538 A L (num M q) (num M b) n T start W h
 have h0:feval E (Arithmetic.push A.zero ρ) (quietD3538 j stay):=
  (quietExact3538 A P _ _ _ _ _ _ _ _ _ j stay).mpr (fun _=>by rw [(C).add0];exact ⟨fun _ _=>⟨Iff.rfl,Iff.rfl⟩,hHead⟩)
 have hstep(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) (quietD3538 j stay)):
  feval E (Arithmetic.push (A.succ k) ρ) (quietD3538 j stay):=by
   apply (quietExact3538 A P _ _ _ _ _ _ _ _ _ j stay).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨hPrevCells,hPrevHead⟩:=(quietExact3538 A P _ _ _ _ _ _ _ _ _ j stay).mp hPrev (lt_le A _ _ hlt)
   obtain ⟨s,hs,hSt,hTable⟩:=hRows k hlt
   obtain ⟨hCells,hNextHead⟩:=quietTapeRow3538 A P raw q b s j stay hs hj n T (A.add start k) W F h
    hTrace hi ho hSt hPrevHead hTable
   rw [shiftedSucc2989 A P start k] at hCells hNextHead
   exact ⟨fun p hp=>⟨(hPrevCells p hp).1.trans (hCells p hp).1,(hPrevCells p hp).2.trans (hCells p hp).2⟩,hNextHead⟩
 exact (quietExact3538 A P _ _ _ _ _ _ _ _ _ j stay).mp
   (expanded_induction A C (quietD3538 j stay) ρ h0 hstep L) (le_refl A C _)

-- First-exit state set closure proves every preceding actual state
-- stays inside the specified verifier set. No per-row assumptions.
include P in
theorem quietFirstExit3538(raw:List Bool)(q b j:Nat)(stay:Bool)(hj:j<5)(states exits:List Nat)
 (n T start L W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(ho:leP A h T)
 (hStates:∀s∈states,s<q)
 (hNoExit:∀k,ltP A k L→¬StateIn3514 A P (num M q) (num M b) n T (A.add start k) W exits)
 (hBase:StateIn3514 A P (num M q) (num M b) n T start W states)
 (hHead:stay=true→(M).bit (headAtI M (num M q) (num M b) n T start (num M j) h) W)
 (hTable:StdTestDest3514 raw q b states exits)
 (hQuiet:∀s∈states,StdQuietTape3538 raw q b s j stay):
 QuietFrame3538 A P (num M q) (num M b) n T start (A.add start L) W h j stay:=by
 apply quietTapeSegment3538 A P raw q b j stay hj n T start L W F h hTrace hEnd ho _ hHead
 intro k hk
 have hRow:leP A (A.add start k) T:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ start hk)) hEnd
 obtain ⟨s,hs,hSt⟩:=testSegment3514 A P raw q b states exits n T start k W F hTrace hRow hStates
  (fun z hz=>hNoExit z (le_lt_trans A C _ _ _ hz hk)) hBase hTable
 exact ⟨s,hStates s hs,hSt,hQuiet s hs⟩

-- Least physical state-set exit expressed by the literal arithmetic
-- state-bit formula, no external well-order of the PA model.
def exitD3538(exits:List Nat):DFormula:=stateSetD3514 exits (.var 6) (.var 1) (.var 2) (.var 3) (.var 4) (.add (.var 5) (.var 0))
def exitEnv3538(A:Arithmetic.{0})(q b n T start W:A.α):A.Env:=
 fun i=>if i=0 then q else if i=1 then b else if i=2 then n else if i=3 then T else if i=4 then start else W
theorem exitExact3538(k q b n T start W:A.α)(exits:List Nat):
 feval E (Arithmetic.push k (exitEnv3538 A q b n T start W)) (exitD3538 exits)↔
 StateIn3514 A P q b n T (A.add start k) W exits:=by
 unfold exitD3538
 rw [stateSetExact3514 A P];rfl
include P in
theorem leastExit3538(q b n T start W K:A.α)(exits:List Nat)
 (h:StateIn3514 A P q b n T (A.add start K) W exits):
 ∃k,leP A k K∧StateIn3514 A P q b n T (A.add start k) W exits∧
  ∀j,ltP A j k→¬StateIn3514 A P q b n T (A.add start j) W exits:=by
 obtain ⟨k,hk,hExit,hPre⟩:=leastFormula3490 A P (exitD3538 exits) (exitEnv3538 A q b n T start W) K
   ((exitExact3538 A P _ _ _ _ _ _ _ exits).mpr h)
 exact ⟨k,hk,(exitExact3538 A P _ _ _ _ _ _ _ exits).mp hExit,
  fun j hj hh=>hPre j hj ((exitExact3538 A P _ _ _ _ _ _ _ exits).mpr hh)⟩

#print axioms quietTapeSegment3538
#print axioms quietFirstExit3538
#print axioms exitExact3538
#print axioms leastExit3538
end ATG.PAResearch.L3538
