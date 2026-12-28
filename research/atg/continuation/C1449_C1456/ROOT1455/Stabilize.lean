import Std
namespace ROOT1455

theorem bounded_monotone_stabilizes (r : Nat → Nat)
    (mono : ∀ i j, i ≤ j → r i ≤ r j) (R : Nat)
    (bound : ∀ i, r i ≤ R) :
    ∃ k, ∀ j, k ≤ j → r j = r k := by
  induction R with
  | zero =>
    refine ⟨0, ?_⟩
    intro j _
    have h1 := bound j
    have h2 := bound 0
    omega
  | succ R ih =>
    by_cases h : ∃ k, r k = R+1
    · rcases h with ⟨k,hk⟩
      refine ⟨k, ?_⟩
      intro j hj
      have h1 := mono k j hj
      have h2 := bound j
      omega
    · apply ih
      intro i
      have h1 := bound i
      have h2 : r i ≠ R+1 := fun hi => h ⟨i,hi⟩
      omega

-- Abstract eventual avoidance of every fixed member of a countable list.
theorem eventually_avoids {A : Type} (a : Nat → A) (L : Nat → A → Prop)
    (h : ∀ i j, j ≤ i → ¬ L j (a i)) :
    ∀ j, ∃ cutoff, ∀ i, cutoff ≤ i → ¬ L j (a i) := by
  intro j
  exact ⟨j, fun i hi => h i j hi⟩

-- If a set of successful prefixes has positive mass, discarding o(1) bad
-- source inputs retains positive mass. This is the discrete counting form.
theorem retain_half_mass (good bad keep ε : Nat)
    (hg : 2*ε ≤ good) (hb : bad ≤ ε) (hk : good ≤ keep+bad) :
    ε ≤ keep := by omega

#print axioms bounded_monotone_stabilizes
#print axioms eventually_avoids
#print axioms retain_half_mass
end ROOT1455
