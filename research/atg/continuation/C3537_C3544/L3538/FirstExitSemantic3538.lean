import FirstExit3538
import FlagSegment3530
import TailSegment3514
namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3514 ATG.PAResearch.L3490
open ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3434 ATG.PAResearch.L3506 ATG.PAResearch.L3426 ATG.PAResearch.L3394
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

-- Any literal quiet row segment transports exact paired trits.
include P in
theorem quietPair3538(q b n T i row W j p tr:A.α)
 (h:QuietCells3538 A P q b n T i row W j)(hp:leP A p T):
 pairAtI M W (cellAtI M q b n T i j p) tr→
 pairAtI M W (cellAtI M q b n T row j p) tr:=
 (pairTransport3245 A P W W _ _ _ (h p hp).1 (h p hp).2).mp
include P in
theorem quietCandidate3538(q b n T i row W w width:A.α)
 (h:QuietCells3538 A P q b n T i row W (num M 2))
 (hBound:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P q b n T i W w width)
 (hBlank:BlankTail3514 A P q b n T i W width):
 WitnessTape3434 A P q b n T row W w width∧BlankTail3514 A P q b n T row W width:=by
 refine ⟨⟨quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h (zero_le A C _) hTape.1,
    quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hBound hTape.2.1,fun p hp=>?_⟩,?_⟩
 · have hpB:leP A (sc M p) T:=by
     rw [scEq3005 A P] at hBound ⊢
     exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBound)
   exact ⟨fun hb=>quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hpB ((hTape.2.2 p hp).1 hb),
          fun hb=>quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hpB ((hTape.2.2 p hp).2 hb)⟩
 · intro p hP hp
   exact quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hp (hBlank p hP hp)
include P in
theorem quietCap3538(q b n T i row W total remain:A.α)
 (h:QuietCells3538 A P q b n T i row W (num M 4))
 (hSize:leP A (sc M total) T)
 (hTape:CapTape3522 A P q b n T i W total remain):
 CapTape3522 A P q b n T row W total remain:=by
 have hTotal:leP A total T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hSize
 refine ⟨quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h (zero_le A C _) hTape.1,
   quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hSize hTape.2.1,fun p hp hpt=>?_⟩
 have hB:leP A p T:=le_trans A C _ _ _ hpt hTotal
 exact ⟨fun hr=>quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hB ((hTape.2.2 p hp hpt).1 hr),
        fun hr=>quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hB ((hTape.2.2 p hp hpt).2 hr)⟩

-- Semantic envelope at first exit of actual post-seal test family.
-- Requires a genuinely later physical exit witness, not assumed
-- correctness/firstness; exact classification still separately proved.
include P in
theorem firstExitSemantic3538(raw:List Bool)(q b:Nat)(states:List Nat)
 (n T start L W F fh ch w width total remain:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)
 (hf:leP A fh T)(hc:leP A ch T)(hw:leP A (sc M width) T)(hp:leP A (sc M total) T)(hm:leP A (sc M n) T)
 (hBase:StateIn3514 A P (num M q) (num M b) n T start W states)
 (hExit:StateIn3514 A P (num M q) (num M b) n T (A.add start L) W [22,q])
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T start W fh)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 3) width) W)
 (hCapHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 4) (sc M total)) W)
 (hCandidate:WitnessTape3434 A P (num M q) (num M b) n T start W w width)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hMeasure:Measured3394 A P (num M q) (num M b) n T start n W)
 (hCap:CapTape3522 A P (num M q) (num M b) n T start W total remain)
 (hCert:TestQuietCert3538 raw q b states):
 ∃k,leP A k L∧StateIn3514 A P (num M q) (num M b) n T (A.add start k) W [22,q]∧
 (∀j,ltP A j k→¬StateIn3514 A P (num M q) (num M b) n T (A.add start j) W [22,q])∧
 FlagZero3530 A P (num M q) (num M b) n T (A.add start k) W fh∧
 WitnessTape3434 A P (num M q) (num M b) n T (A.add start k) W w width∧
 BlankTail3514 A P (num M q) (num M b) n T (A.add start k) W width∧
 (M).bit (headAtI M (num M q) (num M b) n T (A.add start k) (num M 3) width) W∧
 Measured3394 A P (num M q) (num M b) n T (A.add start k) n W∧
 (M).bit (headAtI M (num M q) (num M b) n T (A.add start k) (num M 4) (sc M total)) W∧
 CapTape3522 A P (num M q) (num M b) n T (A.add start k) W total remain:=by
 have hw':leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hw
 obtain ⟨k,hk,hExit',hPre,h0,h2,h3,h4⟩:=firstExitEnvelope3538 A P raw q b states n T start L W F fh ch width (sc M total)
  hTrace hEnd hf hc hw' hp hBase hExit hFlag.1 hWidthHead hCapHead hCert
 obtain ⟨hCand',hBlank'⟩:=quietCandidate3538 A P _ _ _ _ _ _ _ _ _ h2.1 hw hCandidate hBlank
 refine ⟨k,hk,hExit',hPre,⟨h0.2 rfl,quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h0.1 hf hFlag.2⟩,hCand',hBlank',
   h3.2 rfl,measuredTransport3514 A P _ _ _ _ _ _ _ hm h3.1 hMeasure,
   h4.2 rfl,quietCap3538 A P _ _ _ _ _ _ _ _ _ h4.1 hp hCap⟩

#print axioms quietPair3538
#print axioms quietCandidate3538
#print axioms quietCap3538
#print axioms firstExitSemantic3538
end ATG.PAResearch.L3538
