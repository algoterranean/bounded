import CarrySyntax3506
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

-- Entire internally long carry prefix, from the actual physical
-- rejection row to first zero or the right sentinel. 
include P in
theorem carryAll3506(raw:List Bool)(q b:Nat)(hq:22<q)
 (n T start ip W F x width limit:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start limit) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hLimit:leP A limit width)(hOnes:∀k,ltP A k limit→(M).bit k x)
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hTable:StdCarryOne3506 raw q b):
 CarryFrame3506 A P (num M q) (num M b) n T (A.add start limit) W x width limit ip:=by
 let ρ:=carryEnv3506 A limit width (num M q) (num M b) n T start W x ip
 have h0:feval E (Arithmetic.push A.zero ρ) carryD3506:=
  (carryExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];exact hBase)
 have hstep(k:A.α)(hprev:feval E (Arithmetic.push k ρ) carryD3506):
  feval E (Arithmetic.push (A.succ k) ρ) carryD3506:=by
   apply (carryExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k limit:=(succ_le_lt A C _ _).mp hK
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNext:=carryStep3506 A P raw q b hq n T (A.add start k) ip W F x width k hTrace hi hWidth hip
    (lt_le_trans A C _ _ _ hlt hLimit) (hOnes k hlt)
    ((carryExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)) hTable
   simpa only [shiftedSucc2989 A P] using hNext
 exact (carryExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp
  (expanded_induction A C carryD3506 ρ h0 hstep limit) (le_refl A C _)

include P in
theorem carryAllZero3506(q b n T row W x width ip:A.α)
 (hFrame:CarryFrame3506 A P q b n T row W x width width ip):
 ∀p,ltP A p width→pairAtI M W (cellAtI M q b n T row J (sc M p)) (num M 0):=by
 intro p hp
 apply (payloadPair3506 A P W _ false).mpr
 simpa [hp] using hFrame.2.2.2.2.2 p hp

#print axioms carryAll3506
#print axioms carryAllZero3506
end ATG.PAResearch.L3506
