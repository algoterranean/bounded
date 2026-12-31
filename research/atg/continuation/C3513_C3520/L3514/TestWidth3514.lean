import TestClosure3514
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.PAResearch.L3426 ATG.PAResearch.L3506 ATG.PAResearch.L3434
open Arithmetic (feval teval)
open ATG.PAResearch.L3386 ATG.PAResearch.L3506 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 3

-- Width/head transport throughout the first actual test before
-- first exit, using the finite state-closure theorem rather than
-- an assumed proof of every intermediate state/width frame.
include P in
theorem testWidth3514(raw:List Bool)(q b:Nat)(states exits:List Nat)
 (n T start L W F wh:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hWH:leP A wh T)
 (hStates:∀s∈states,s<q)
 (hNoExit:∀k,ltP A k L→¬StateIn3514 A P (num M q) (num M b) n T (A.add start k) W exits)
 (hBase:StateIn3514 A P (num M q) (num M b) n T start W states)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T start K wh) W)
 (hTable:StdTestDest3514 raw q b states exits)
 (hEcho:∀s∈states,∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b s tr):
 WidthStable3514 A P (num M q) (num M b) n T start (A.add start L) W wh:=by
 apply widthSegment3514 A P raw q b n T start L W F wh hTrace hEnd hWH _ hHead
 intro k hk
 have hRow:leP A (A.add start k) T:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ start hk)) hEnd
 obtain ⟨s,hs,hSt⟩:=testSegment3514 A P raw q b states exits n T start k W F hTrace hRow hStates
   (fun j hj=>hNoExit j (le_lt_trans A C _ _ _ hj hk)) hBase hTable
 have hj:=tapeLt3370 A P 2 (by decide)
 obtain ⟨hShape,hCells⟩:=(hTrace.shape (A.add start k) hRow).2.2 J (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 obtain ⟨p,_,hp,hu⟩:=hShape
 obtain ⟨tr,htr,hRead⟩:=hCells p hp
 obtain ⟨v,hv,he⟩:=finiteIndex2973 A P tr 2 htr
 subst tr
 exact ⟨s,v,hStates s hs,hEcho s hs v hv,hSt,p,hp,(hu p hp).mpr rfl,hRead⟩

#print axioms testWidth3514
end ATG.PAResearch.L3514
