import FivePlans3245
import SearchPlan3407
namespace ATG.PAResearch.D3412
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.PAResearch.L3245 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407
open ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "B" => expanded_beta A C
-- Exactly three paid internal beta histories for all five actual work plans.
include P in
theorem plansTwo3412(q b n T i r code W:A.α)
    (h:∀j,ltP A j (num M 2)→SearchWorkPlan3407 A P q b n T i r code W j):
    ∃oa ob na nb wa wb,∀j,ltP A j (num M 2)→
      let old:=beta E oa ob j;let new:=beta E na nb j;let wr:=beta E wa wb j
      leP A old i∧leP A old T∧(M).bit (sHeadAt M q b n T i j old) W∧
      leP A new (A.succ i)∧leP A new T∧
      leP A wr (num M 2)∧pairAtI M code (sAction M q b r j) wr∧
      ∃mv,leP A mv (num M 2)∧pairAtI M code (sAction M q b r (A.add (sc M (num M 2)) j)) mv∧
        moveI M old new mv:=by
  classical
  have ht:∀j,∃old new wr mv,ltP A j (num M 2)→
      leP A old i∧leP A old T∧(M).bit (sHeadAt M q b n T i j old) W∧
      leP A new (A.succ i)∧leP A new T∧
      leP A wr (num M 2)∧pairAtI M code (sAction M q b r j) wr∧
      leP A mv (num M 2)∧pairAtI M code (sAction M q b r (A.add (sc M (num M 2)) j)) mv∧
        moveI M old new mv:=by
    intro j
    by_cases hj:ltP A j (num M 2)
    · obtain ⟨old,new,wr,mv,hh⟩:=h j hj
      exact ⟨old,new,wr,mv,fun _=>hh⟩
    · exact ⟨A.zero,A.zero,A.zero,A.zero,fun hh=>False.elim (hj hh)⟩
  choose old new wr mv hp using ht
  obtain ⟨oa,ob,ho⟩:=betaFive3245 A P old
  obtain ⟨na,nb,hn⟩:=betaFive3245 A P new
  obtain ⟨wa,wb,hw⟩:=betaFive3245 A P wr
  refine ⟨oa,ob,na,nb,wa,wb,?_⟩
  intro j hj
  dsimp only
  have hj5:ltP A j (num M 5):=lt_le_trans A C _ _ _ hj (numMono2965 A P 2 5 (by decide))
  rw [ho j hj5,hn j hj5,hw j hj5]
  exact ⟨(hp j hj).1,(hp j hj).2.1,(hp j hj).2.2.1,(hp j hj).2.2.2.1,
    (hp j hj).2.2.2.2.1,(hp j hj).2.2.2.2.2.1,(hp j hj).2.2.2.2.2.2.1,
    mv j,(hp j hj).2.2.2.2.2.2.2⟩
#print axioms plansTwo3412
end ATG.PAResearch.D3412
