import GuardedCantorFiberNecessity

set_option maxHeartbeats 2000000
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Set
open scoped Cardinal
noncomputable section

theorem cantorFiber_minima (S : Set Nat) (u : ResourcePoint) (hu : u∈cantorFiber S) :
    (7/10:ℝ)≤u.1 ∧ (1/4:ℝ)≤u.2 := by
  rcases hu with h|⟨x,⟨n,hn,rfl⟩,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl <;> norm_num [frontierPoint]
  · have h:=fiberIndex_bounds n
    dsimp [frontierPoint]
    constructor <;> linarith

theorem cantorFiber_first_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S : Set Nat) (k a d : Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    cantorFiberTheory p q S (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔
      rate a d<7/10 := by
  constructor
  · intro H
    let u:=frontierPoint (3/10)
    have hu : u∈cantorFiber S := cantorFiber_endpoint_hi S
    have hp:=cantorFiber_proper S u hu
    have hh:=(closedTwoPrime_first_spectrum p q hpq k hp.1 hp.2.2.1 hp.1.le ha hd had).mp (H u hu).2
    dsimp [u,frontierPoint] at hh
    linarith
  · intro H u hu
    have hp:=cantorFiber_proper S u hu
    exact ⟨universalClose_closed _,(closedTwoPrime_first_spectrum p q hpq k hp.1 hp.2.2.1 hp.1.le ha hd had).mpr
      (H.trans_le (cantorFiber_minima S u hu).1)⟩

theorem cantorFiber_second_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S : Set Nat) (k a d : Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    cantorFiberTheory p q S (universalClose (guardedNativeGrant a d (q^(k+1)))) ↔
      rate a d<1/4 := by
  constructor
  · intro H
    let u:=frontierPoint (1/4)
    have hu : u∈cantorFiber S := cantorFiber_endpoint_lo S
    have hp:=cantorFiber_proper S u hu
    exact (closedTwoPrime_second_spectrum p q hpq k hp.2.1 hp.2.2.2 hp.2.1.le ha hd had).mp (H u hu).2
  · intro H u hu
    have hp:=cantorFiber_proper S u hu
    exact ⟨universalClose_closed _,(closedTwoPrime_second_spectrum p q hpq k hp.2.1 hp.2.2.2 hp.2.1.le ha hd had).mpr
      (H.trans_le (cantorFiber_minima S u hu).2)⟩

/-- A full Cantor-sized family of actual distinct theories, with identical
    individual p- and q-prime-power cuts and arbitrary reverse-subset order. -/
theorem cantorFiber_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Cardinal.mk (Set.range (cantorFiberTheory p q))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq _ (cantorFiberTheory_injective p q hpq)]
  exact Cardinal.mk_set_nat

theorem cantorFiber_nonEffective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Cardinal.mk (Set.range (cantorFiberTheory p q)\effectiveSyntactic : Set Theory)=Cardinal.continuum :=
  continuum_minus_countable _ _ (cantorFiber_continuum p q hpq) effectiveSyntactic_countable

#print axioms cantorFiber_minima
#print axioms cantorFiber_first_exact
#print axioms cantorFiber_second_exact
#print axioms cantorFiber_continuum
#print axioms cantorFiber_nonEffective
end
end ATG.GuardedResourcePrograms
