import CandidateSyntax3402
import CandidateRow3402
namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Whole actual state4 body or state6 phase with unchanged candidate tape.
-- State4 marker-write excluded from segment; handled by candidateWidthStep.
include P in
theorem stableCandidateSegment3402(raw:List Bool)(q b z:Nat)(hz:z<q)(hz3:z≠3)
    (s n T start W F h:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdCandidateWidth3402 raw q b z)
    (hEnd:leP A (A.add start s) T)(ho:leP A h T)
    (hState:∀k,ltP A k s→∃ip,leP A ip (sc M n)∧
      (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M z)) W∧
      (M).bit (inputAtI M (num M q) (num M b) n T (A.add start k) ip) W∧
      (z=4→ip≠sc M n))
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T start J h) W):
    StableCandidate3402 A P (num M q) (num M b) n T start (A.add start s) W h:=by
  classical
  let q':=num M q
  let b':=num M b
  let ρ:=stableEnv3402 A s q' b' n T start W h
  have hBase:StableCandidate3402 A P q' b' n T start (A.add start A.zero) W h:=by
    rw [(C).add0]
    exact ⟨hHead,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
  have hb:feval E (Arithmetic.push A.zero ρ) stableD3402:=
    (stableExact3402 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) stableD3402):
      feval E (Arithmetic.push (A.succ k) ρ) stableD3402:=by
    apply (stableExact3402 A P _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    obtain ⟨hOld,hEq⟩:=(stableExact3402 A P _ _ _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt)
    obtain ⟨ip,hip,hst,hin,hNot⟩:=hState k hlt
    have hj:=tapeLt3370 A P 2 (by decide)
    obtain ⟨v,_,hv⟩:=((hTrace.shape (A.add start k) (lt_le A _ _ hi)).2.2 J (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).2 h ho
    obtain ⟨hNew,_,hw,hKeep⟩:=candidateWidthStep3402 A P raw q b z hz n T (A.add start k) ip h W F v hTrace hi ho hip hst hin hOld hv hTable
    have hN:¬(z=3∨z=4∧ip=sc M n):=fun hh=>hh.elim hz3 (fun hh=>hNot hh.1 hh.2)
    simp only [hz3,if_false] at hNew
    simp only [hN,if_false] at hw
    rw [shiftedSucc2989 A P start k] at hNew hw hKeep
    refine ⟨hNew,fun p hp=>?_⟩
    by_cases he:p=h
    · subst p
      have hh:=pairBits3269 A P W W _ _ v hv hw
      exact ⟨(hEq h ho).1.trans hh.1,(hEq h ho).2.trans hh.2⟩
    · have hh:=hKeep p hp he
      exact ⟨(hEq p hp).1.trans hh.1,(hEq p hp).2.trans hh.2⟩
  exact (stableExact3402 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C stableD3402 ρ hb hs s) (le_refl A C _)
#print axioms stableCandidateSegment3402
end ATG.PAResearch.L3402
