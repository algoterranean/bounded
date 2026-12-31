import CandidateAdvance3498
import CapRewind3434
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

def CarryTape3506(q b n T row W x width k:A.α):Prop:=
 pairAtI M W (cellAtI M q b n T row J A.zero) (num M 2)∧
 pairAtI M W (cellAtI M q b n T row J (sc M width)) (num M 2)∧
 ∀p,ltP A p width→
   ¬(M).bit (cellAtI M q b n T row J (sc M p)) W∧
   ((M).bit (sc M (cellAtI M q b n T row J (sc M p))) W↔
      (¬ltP A p k∧(M).bit p x))

def CarryFrame3506(q b n T row W x width k ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (num M 22)) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row J (sc M k)) W∧
 CarryTape3506 A P q b n T row W x width k

-- Actual little-endian representation: trit0 has both bits clear;
-- trit1 has only the second set.
include P in
theorem payloadPair3506(W a:A.α)(tr:Bool):
 pairAtI M W a (num M (if tr then 1 else 0))↔
 ¬(M).bit a W∧((M).bit (sc M a) W↔tr=true):=by
 cases tr <;> unfold pairAtI
 all_goals
   have h01:num M 0≠num M 1:=fun h=>(by decide : (0:Nat)≠1) ((numEq3370 A P 0 1).mp h)
   have h02:num M 0≠num M 2:=fun h=>(by decide : (0:Nat)≠2) ((numEq3370 A P 0 2).mp h)
   have h12:num M 1≠num M 2:=fun h=>(by decide : (1:Nat)≠2) ((numEq3370 A P 1 2).mp h)
   rw [oneNum3370 A P]
   change _ ∨ _ ∨ _ ↔ _
   simp [h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12,show (M).zero=num M 0 from rfl]

include P in
theorem carryBase3506(q b n T row W x width ip:A.α)
 (hTape:WitnessTape3434 A P q b n T row W x width)
 (hs:(M).bit (stateAtI M q b n T row (num M 22)) W)
 (hi:(M).bit (inputAtI M q b n T row ip) W)
 (hh:(M).bit (headAtI M q b n T row J (sc M A.zero)) W):
 CarryFrame3506 A P q b n T row W x width A.zero ip:=by
 classical
 refine ⟨hs,hi,hh,hTape.1,hTape.2.1,fun p hp=>?_⟩
 have hn:¬ltP A p A.zero:=fun h=>lt_irrefl A C _ (lt_le_trans A C _ _ _ h (zero_le A C _))
 by_cases hb:(M).bit p x
 · have h:=(payloadPair3506 A P W _ true).mp ((hTape.2.2 p hp).1 hb)
   simpa [hn,hb] using h
 · have h:=(payloadPair3506 A P W _ false).mp ((hTape.2.2 p hp).2 hb)
   simpa [hn,hb] using h

include P in
theorem carryActive3506(q b n T row W x width k ip:A.α)
 (hFrame:CarryFrame3506 A P q b n T row W x width k ip)
 (hk:ltP A k width)(hb:(M).bit k x):
 pairAtI M W (cellAtI M q b n T row J (sc M k)) (num M 1):=by
 apply (payloadPair3506 A P W _ true).mpr
 simpa [lt_irrefl A C k,hb] using hFrame.2.2.2.2.2 k hk

include P in
theorem carryZero3506(q b n T row W x width k ip:A.α)
 (hFrame:CarryFrame3506 A P q b n T row W x width k ip)
 (hk:ltP A k width)(hb:¬(M).bit k x):
 pairAtI M W (cellAtI M q b n T row J (sc M k)) (num M 0):=by
 apply (payloadPair3506 A P W _ false).mpr
 simpa [lt_irrefl A C k,hb] using hFrame.2.2.2.2.2 k hk

#print axioms payloadPair3506
#print axioms carryBase3506
#print axioms carryActive3506
#print axioms carryZero3506
end ATG.PAResearch.L3506
