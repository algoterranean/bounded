import Std

/-!
L1019 finite ambiguity: abstract counting and guarded-type isolation.
The ordinary count k_T along U is supplied by the actual finite partition;
this module does NOT construct an ultrafilter or prove ANGC bad-event
exclusion. The finite-list lemma is the pointwise counting implication.
-/
namespace FiberTypeRestriction

/-- Nonempty families of ordinary natural counts attain a minimum. -/
theorem minimum_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ k, P k ∧ ∀ n, P n → k ≤ n := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases q : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := q
      exact ih m hm hp
    · refine ⟨n, hn, ?_⟩
      intro m hp
      exact Nat.le_of_not_gt (fun hlt => q ⟨m, hlt, hp⟩)

/-- Count classes of finite restrictions along U, with a refinement operation
    by any current true guard. These counts are ordinary naturals in the
    bounded-ambiguity case. One finite restriction has no further decreasing
    refinement. -/
theorem minimal_type {T G : Type} (base : T) (count : T → Nat)
    (refine : T → G → T)
    (monotone : ∀ (t : T) (g : G), count (refine t g) ≤ count t) :
    ∃ t : T, ∀ g : G, count (refine t g) = count t := by
  have nonempty : ∃ n, ∃ t : T, count t = n := ⟨count base, base, rfl⟩
  obtain ⟨k, ⟨t, ht⟩, hmin⟩ := minimum_nat _ nonempty
  refine ⟨t, fun g => ?_⟩
  have lower : k ≤ count (refine t g) :=
    hmin _ ⟨refine t g, rfl⟩
  rw [← ht] at lower
  exact Nat.le_antisymm (monotone t g) lower

/-- Any actual finite list of candidate witnesses whose cardinality is
    unchanged by filtering has no candidate violating the tested guard. -/
theorem pointwise_uniform {Z : Type} (candidates : List Z) (S : Z → Bool)
    (same : (candidates.filter S).length = candidates.length) :
    ∀ z : Z, z ∈ candidates → S z = true :=
  List.length_filter_eq_length_iff.mp same

/-- Equivalent strict shrink statement: one excluded actual candidate
    makes strict cardinality decrease. -/
theorem pointwise_pruning {Z : Type} (candidates : List Z) (S : Z → Bool)
    (z : Z) (member : z ∈ candidates) (bad : S z = false) :
    (candidates.filter S).length < candidates.length := by
  have le := List.length_filter_le S candidates
  have ne : (candidates.filter S).length ≠ candidates.length := by
    intro same
    have ok := pointwise_uniform candidates S same z member
    rw [bad] at ok
    exact Bool.noConfusion ok
  exact Nat.lt_of_le_of_ne le ne

#print axioms minimum_nat
#print axioms minimal_type
#print axioms pointwise_uniform
#print axioms pointwise_pruning

end FiberTypeRestriction
