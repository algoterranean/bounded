import GuardedCantorFiberSufficiency
import GuardedCompactPresentation

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- A finite actual proof at the limiting rational point persists throughout
the tail of the explicit Cantor fiber. Closedness is retained. -/
theorem cantorFiber_proof_tail (p q : Nat) (z : FullFormula)
    (h : mixedPointTheory p q (frontierPoint (1/4)) z) :
    ∃ N : Nat, ∀ n ≥ N, mixedPointTheory p q (frontierPoint (fiberIndex n)) z := by
  obtain ⟨L,hL,hD⟩ := finite_point_conj p q (frontierPoint (1/4)) z h.2
  have hc : Continuous frontierPoint :=
    (continuous_const.sub continuous_id).prodMk continuous_id
  have hh : Tendsto (fun n=>frontierPoint (fiberIndex n)) atTop (𝓝 (frontierPoint (1/4))) :=
    hc.continuousAt.tendsto.comp fiberIndex_tendsto
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh ((conjRegion_open L).mem_nhds hL))
  refine ⟨N,fun n hn=>⟨h.1,?_⟩⟩
  obtain hhL := hN n hn
  apply Derives.impE
  · exact derives_mono (fun _ hx=>by
      obtain ⟨w,hw,rfl⟩:=hx
      exact ⟨w,Or.inl hw,rfl⟩) hD
  · apply conjunction_intro
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    exact .axiomOf (sideGrant_ax p q _ _ 0 a (hhL a ha))

/-- Exact finite-prefix characterization of the real theorem set, not
merely the propositional fragment or a semantic approximation. -/
theorem cantorFiber_finite_query (p q : Nat) (S : Set Nat) (z : FullFormula) :
    cantorFiberTheory p q S z ↔
      mixedPointTheory p q (frontierPoint (1/4)) z ∧
      mixedPointTheory p q (frontierPoint (3/10)) z ∧
      ∃ N : Nat, (∀ n ≥ N, mixedPointTheory p q (frontierPoint (fiberIndex n)) z) ∧
        ∀ n < N, n∈S → mixedPointTheory p q (frontierPoint (fiberIndex n)) z := by
  constructor
  · intro h
    have h₀ := h _ (cantorFiber_endpoint_lo S)
    have h₁ := h _ (cantorFiber_endpoint_hi S)
    obtain ⟨N,hN⟩ := cantorFiber_proof_tail p q z h₀
    exact ⟨h₀,h₁,N,hN,fun n _ hn=>h _ ((cantorFiber_point S n).mpr hn)⟩
  · rintro ⟨h₀,h₁,N,hN,hS⟩ u hu
    rcases hu with h|⟨x,⟨n,hn,rfl⟩,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · exact h₀
      · exact h₁
    · by_cases h:n<N
      · exact hS n h hn
      · exact hN n (Nat.le_of_not_gt h)

/-- In the product topology on subset codes, each output membership is
locally constant. In fact the finite input bound is independent of S.
This is the exact finite-use portion of the advertised oracle theorem. -/
theorem cantorFiber_uniform_finite_use (p q : Nat) (z : FullFormula) :
    ∃ N : Nat, ∀ S T : Set Nat, (∀ n<N,n∈S ↔ n∈T) →
      (cantorFiberTheory p q S z ↔ cantorFiberTheory p q T z) := by
  classical
  by_cases h₀ : mixedPointTheory p q (frontierPoint (1/4)) z
  · obtain ⟨N,hN⟩:=cantorFiber_proof_tail p q z h₀
    refine ⟨N,fun S T hST=>?_⟩
    constructor
    · intro h
      apply (cantorFiber_finite_query p q T z).mpr
      exact ⟨h₀,h _ (cantorFiber_endpoint_hi S),N,hN,
        fun n hn ht=>h _ ((cantorFiber_point S n).mpr ((hST n hn).mpr ht))⟩
    · intro h
      apply (cantorFiber_finite_query p q S z).mpr
      exact ⟨h₀,h _ (cantorFiber_endpoint_hi T),N,hN,
        fun n hn hs=>h _ ((cantorFiber_point T n).mpr ((hST n hn).mp hs))⟩
  · exact ⟨0,fun S T _=>iff_of_false (fun h=>h₀ (h _ (cantorFiber_endpoint_lo S)))
      (fun h=>h₀ (h _ (cantorFiber_endpoint_lo T)))⟩

/-- Concrete primitive-recursive isolating clause reduction. The oracle
returns the complement of S, so one bit flip recovers S. -/
theorem cantorFiber_index_theorem_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (S : Set Nat) (n : Nat) :
    cantorFiberTheory p q S (boxFormula p q (indexBox n)) ↔ n∉S :=
  (compactCommon_box p q hpq _ (cantorFiber_proper S) _ (indexBox_valid n)).trans
    (indexBox_avoid_iff S n)

theorem cantorFiber_index_primitive (p q : Nat) :
    Primrec (fun n : Nat=>godelFull (boxFormula p q (indexBox n))) :=
  (boxFormula_code_prim p q).comp indexBox_prim

#print axioms cantorFiber_proof_tail
#print axioms cantorFiber_finite_query
#print axioms cantorFiber_uniform_finite_use
#print axioms cantorFiber_index_theorem_iff
#print axioms cantorFiber_index_primitive
end
end ATG.GuardedResourcePrograms
