import RowPlan3237
namespace ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "B" => expanded_beta A C
include P in
theorem betaFive3245(f:A.α→A.α):
    ∃a b,∀j,ltP A j (num M 5)→beta E a b j=f j:=by
  obtain ⟨a0,b0,h0⟩:=(B).singleton (f (num M 0))
  obtain ⟨a1,b1,hpre1,h1⟩:=(B).append a0 b0 (num M 0) (f (num M 1))
  obtain ⟨a2,b2,hpre2,h2⟩:=(B).append a1 b1 (num M 1) (f (num M 2))
  obtain ⟨a3,b3,hpre3,h3⟩:=(B).append a2 b2 (num M 2) (f (num M 3))
  obtain ⟨a4,b4,hpre4,h4⟩:=(B).append a3 b3 (num M 3) (f (num M 4))
  have h1':beta E a1 b1 (num M 1)=f (num M 1):=by
    change beta E a1 b1 (A.succ (num M 0))=f (num M 1) at h1
    rwa [←numSucc2973 A P 0] at h1
  have h2':beta E a2 b2 (num M 2)=f (num M 2):=by
    change beta E a2 b2 (A.succ (num M 1))=f (num M 2) at h2
    rwa [←numSucc2973 A P 1] at h2
  have h3':beta E a3 b3 (num M 3)=f (num M 3):=by
    change beta E a3 b3 (A.succ (num M 2))=f (num M 3) at h3
    rwa [←numSucc2973 A P 2] at h3
  have h4':beta E a4 b4 (num M 4)=f (num M 4):=by
    change beta E a4 b4 (A.succ (num M 3))=f (num M 4) at h4
    rwa [←numSucc2973 A P 3] at h4
  refine ⟨a4,b4,?_⟩
  intro j hj
  have hj4:leP A j (num M 4):=by
    rw [numSucc2973 A P 4] at hj;exact (lt_succ_le A C _ _).mp hj
  obtain ⟨k,hk,he⟩:=finiteIndex2973 A P j 4 hj4
  subst j;interval_cases k
  · exact (hpre4 _ (numMono2965 A P 0 3 (by decide))).trans
      ((hpre3 _ (numMono2965 A P 0 2 (by decide))).trans
      ((hpre2 _ (numMono2965 A P 0 1 (by decide))).trans
      ((hpre1 _ (numMono2965 A P 0 0 (by decide))).trans h0)))
  · exact (hpre4 _ (numMono2965 A P 1 3 (by decide))).trans
      ((hpre3 _ (numMono2965 A P 1 2 (by decide))).trans
      ((hpre2 _ (numMono2965 A P 1 1 (by decide))).trans h1'))
  · exact (hpre4 _ (numMono2965 A P 2 3 (by decide))).trans
      ((hpre3 _ (numMono2965 A P 2 2 (by decide))).trans h2')
  · exact (hpre4 _ (numMono2965 A P 3 3 (by decide))).trans h3'
  · exact h4'

-- Exactly three paid internal beta histories for all five actual work plans.
include P in
theorem plansFive3245(q b n T i r code W:A.α)
    (h:∀j,ltP A j (num M 5)→WorkPlan3237 A P q b n T i r code W j):
    ∃oa ob na nb wa wb,∀j,ltP A j (num M 5)→
      let old:=beta E oa ob j;let new:=beta E na nb j;let wr:=beta E wa wb j
      leP A old i∧leP A old T∧(M).bit (headAtI M q b n T i j old) W∧
      leP A new (A.succ i)∧leP A new T∧
      leP A wr (num M 2)∧pairAtI M code (actionAtI M q b r j) wr∧
      ∃mv,leP A mv (num M 2)∧pairAtI M code (actionAtI M q b r (A.add (sc M (num M 5)) j)) mv∧
        moveI M old new mv:=by
  classical
  have ht:∀j,∃old new wr mv,ltP A j (num M 5)→
      leP A old i∧leP A old T∧(M).bit (headAtI M q b n T i j old) W∧
      leP A new (A.succ i)∧leP A new T∧
      leP A wr (num M 2)∧pairAtI M code (actionAtI M q b r j) wr∧
      leP A mv (num M 2)∧pairAtI M code (actionAtI M q b r (A.add (sc M (num M 5)) j)) mv∧
        moveI M old new mv:=by
    intro j
    by_cases hj:ltP A j (num M 5)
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
  rw [ho j hj,hn j hj,hw j hj]
  exact ⟨(hp j hj).1,(hp j hj).2.1,(hp j hj).2.2.1,(hp j hj).2.2.2.1,
    (hp j hj).2.2.2.2.1,(hp j hj).2.2.2.2.2.1,(hp j hj).2.2.2.2.2.2.1,
    mv j,(hp j hj).2.2.2.2.2.2.2⟩
#print axioms betaFive3245
#print axioms plansFive3245
end ATG.PAResearch.L3245
