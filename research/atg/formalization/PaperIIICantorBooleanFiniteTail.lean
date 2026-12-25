import PaperIIICantorExplicitTail

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
noncomputable section
set_option maxHeartbeats 3000000

theorem cantorPoint_boolean_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u:ResourcePoint) (hu:properPoint u) (e:BooleanProbeExpr) :
    mixedPointTheory p q u (e.formula p q) ↔
      ∀ v:SideProbe→Prop,e.compatible u.1 u.2 v → e.eval v := by
  have he : Provable (closedTwoPrime p q u.1 u.2 0) (e.formula p q) ↔
      Provable (twoPrimeCut p q u.1 u.2 0) (e.formula p q) := by
    apply ATGPaperIIIInterpreterSchedule.actual_theory_equivalence
    intro M
    exact closedSeed_models_iff M _
  change fullScoped 0 0 (e.formula p q) ∧ _ ↔ _
  rw [and_iff_right (e.closed p q),he,←mixedCut_provable_iff]
  exact mixedCut_boolean_exact p q hpq hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hu.1.le hu.2.1.le e

theorem cantorBoolean_tail (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (e:BooleanProbeExpr) (n:Nat) (hn:probeDenBound e.support≤n)
    (h:mixedPointTheory p q (frontierPoint (1/4)) (e.formula p q)) :
    mixedPointTheory p q (frontierPoint (fiberIndex n)) (e.formula p q) := by
  have h₀ := cantorFiber_proper (∅:Set Nat) _ (cantorFiber_endpoint_lo ∅)
  have hₙ := cantorFiber_proper ({n}:Set Nat) _ ((cantorFiber_point {n} n).mpr (by simp))
  apply (cantorPoint_boolean_exact p q hpq _ hₙ e).mpr
  intro v hv
  exact (cantorPoint_boolean_exact p q hpq _ h₀ e).mp h v
    (cantorFiber_boolean_compatible_tail e v n hn hv)

/-- Exact finite query bound for the original propositional fragment.
Unlike arbitrary arithmetic statements, no proof support search is
needed to determine the bound; it is the sum of written denominators. -/
theorem cantorBoolean_query_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (e:BooleanProbeExpr) :
    cantorFiberTheory p q S (e.formula p q) ↔
      mixedPointTheory p q (frontierPoint (1/4)) (e.formula p q) ∧
      mixedPointTheory p q (frontierPoint (3/10)) (e.formula p q) ∧
      ∀ n<probeDenBound e.support,n∈S →
        mixedPointTheory p q (frontierPoint (fiberIndex n)) (e.formula p q) := by
  constructor
  · intro h
    exact ⟨h _ (cantorFiber_endpoint_lo S),h _ (cantorFiber_endpoint_hi S),
      fun n _ hn=>h _ ((cantorFiber_point S n).mpr hn)⟩
  · rintro ⟨h₀,h₁,hP⟩
    exact (cantorFiber_finite_query p q S _).mpr
      ⟨h₀,h₁,probeDenBound e.support,fun n hn=>cantorBoolean_tail p q hpq e n hn h₀,hP⟩
#print axioms cantorPoint_boolean_exact
#print axioms cantorBoolean_tail
#print axioms cantorBoolean_query_exact
end
end ATG.GuardedResourcePrograms
