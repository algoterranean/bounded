import TV0ClosedMixedPareto

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
noncomputable section

theorem closedSeed_models_iff (M : Model) (T : Theory) :
    Satisfies M (closedSeed T) ↔ Satisfies M T := by
  constructor
  · intro hs z hz n s
    have h := hs (universalClose z) ⟨z,hz,rfl⟩ n s
    exact universalClose_elim M z n n s s h
  · exact closedSeed_satisfies M T

/-- Each fully closed two-prime Pareto system is strictly between the
    literal closed-base and TV0 at the level of model entailment.
    Strictness has explicit generated nonstandard models; unlike merely
    finite satisfiability, each witness satisfies every axiom of its source. -/
theorem closedMixedPareto_semantic_interval (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (x : ParetoParameter) :
    (∀ M : Model.{0,0}, Satisfies M TV0Axiom →
      Satisfies M (closedTwoPrime p q (1-x.val) x.val 0)) ∧
    (∀ M : Model.{0,0}, Satisfies M (closedTwoPrime p q (1-x.val) x.val 0) →
      Satisfies M (closedSeed V0.Axiom)) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (closedSeed V0.Axiom) ∧
      ¬Satisfies (hull G) (closedTwoPrime p q (1-x.val) x.val 0)) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (closedTwoPrime p q (1-x.val) x.val 0) ∧
      ¬Satisfies (hull G) TV0Axiom) := by
  have hx : 0<x.val := x.property.1
  have hx' : x.val<1/3 := x.property.2
  have hs : 0<1-x.val := by linarith
  have hs' : 1-x.val<1 := by linarith
  refine ⟨fun M hTV=>TV0_satisfies_closedTwoPrimeZero M hTV p q _ _,?_,?_,?_⟩
  · intro M hm
    apply (closedSeed_models_iff M V0.Axiom).mpr
    intro z hz n s
    exact (closedSeed_models_iff M _).mp hm z (Or.inl hz) n s
  · obtain ⟨G,hV,hnot⟩ := twoPrime_semantic_strict_base p q hpq (t:=x.val) (b:=0) hs hs'.le
    exact ⟨G,(closedSeed_models_iff _ _).mpr hV,fun hh=>hnot ((closedSeed_models_iff _ _).mp hh)⟩
  · obtain ⟨G,hM,hnot⟩ := twoPrime_semantic_strict_ceiling p q hpq (t:=x.val) (b:=0) hs hs' hs.le
    exact ⟨G,(closedSeed_models_iff _ _).mpr hM,hnot⟩

#print axioms closedSeed_models_iff
#print axioms closedMixedPareto_semantic_interval
end
end ATG.GuardedResourcePrograms
