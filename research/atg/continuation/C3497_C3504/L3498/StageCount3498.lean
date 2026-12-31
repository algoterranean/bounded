import OrdinalEnumeration3498
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "p2" => powRun A P (twoA A)

-- Exact number of attempted candidates if a stage does not stop early
-- at a successful witness. Positive numeric words 1..count inclusive.
-- Here s is number of candidate tests, NOT native step time.
def MaxTrials3498(last s k:A.α):Prop:=leP A k last∧leP A k s∧(k=last∨k=s)
include P in
theorem maxTrialsExists3498(last s:A.α):∃k,MaxTrials3498 A last s k:=by
 rcases le_total A C last s with h|h
 · exact ⟨last,le_refl A C _,h,Or.inl rfl⟩
 · exact ⟨s,h,le_refl A C _,Or.inr rfl⟩
include P in
theorem maxTrialsUnique3498(last s k l:A.α)(hk:MaxTrials3498 A last s k)(hl:MaxTrials3498 A last s l):k=l:=by
 rcases hk.2.2 with rfl|rfl
 · exact le_antisymm A C _ _ (by rcases hl.2.2 with rfl|rfl;exact le_refl A C _;exact hk.2.1) hl.1
 · exact le_antisymm A C _ _ (by rcases hl.2.2 with rfl|rfl;exact hk.1;exact le_refl A C _) hl.2.1

include P in
theorem noEarlyStopStageRange3498(n last a b s k x:A.α)
 (he:CandidateEnum3498 A P n last a b)(hk:MaxTrials3498 A last s k):
 (∃j,ltP A j last∧ltP A j s∧beta E a b j=x)↔ltP A A.zero x∧leP A x k:=by
 rw [stageCoverage3498 A P n last a b s x he,candidateDomainRange3498 A P x n,←he.cutoff,lt_succ_le A C]
 constructor
 · rintro ⟨⟨hpos,hLast⟩,hS⟩
   refine ⟨hpos,?_⟩
   rcases hk.2.2 with rfl|rfl
   · exact hLast
   · exact hS
 · rintro ⟨hpos,h⟩
   exact ⟨⟨hpos,le_trans A C _ _ _ h hk.1⟩,le_trans A C _ _ _ h hk.2.1⟩

include P in
theorem noEarlyStopStageFull3498(n last a b s k:A.α)
 (he:CandidateEnum3498 A P n last a b)(hk:MaxTrials3498 A last s k):
 k=last↔∀x,CandidateDomain3498 A P x n→∃j,ltP A j last∧ltP A j s∧beta E a b j=x:=by
 rw [stageExhaustive3498 A P n last a b s he]
 constructor
 · intro h;exact h ▸ hk.2.1
 · intro hs
   rcases hk.2.2 with h|h
   · exact h
   · exact le_antisymm A C _ _ hk.1 (h.symm ▸ hs)

#print axioms maxTrialsExists3498
#print axioms maxTrialsUnique3498
#print axioms noEarlyStopStageRange3498
#print axioms noEarlyStopStageFull3498
end ATG.PAResearch.L3498
