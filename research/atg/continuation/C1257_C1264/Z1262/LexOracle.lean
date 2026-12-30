import Std
set_option autoImplicit false
namespace Z1262

abbrev Answers := Nat → Bool

def firstDiff (a b : Answers) (j : Nat) : Prop :=
  (∀ i, i < j → a i = b i) ∧ a j ≠ b j

-- At first divergence a validated alternative cannot falsely claim YES
-- to the very same deterministic oracle query.
theorem true_first_divergence (truth alt : Answers) (j : Nat)
    (h : firstDiff truth alt j)
    (positiveSound : (∀ i, i < j → truth i = alt i) →
      alt j = true → truth j = true) :
    truth j = true ∧ alt j = false := by
  have hs := h.1
  have hd := h.2
  cases ht : truth j <;> cases ha : alt j <;> simp_all [firstDiff]

def lexGreater (a b : Answers) : Prop :=
  ∃ j, (∀ i, i < j → a i = b i) ∧ a j = true ∧ b j = false

theorem validated_not_above_truth (truth alt : Answers)
    (positiveSound : ∀ j, (∀ i, i < j → truth i = alt i) →
      alt j = true → truth j = true) :
    ¬ lexGreater alt truth := by
  intro h
  rcases h with ⟨j, hprefix, ha, ht⟩
  have hp : ∀ i, i < j → truth i = alt i :=
    fun i hi => (hprefix i hi).symm
  have htrue := positiveSound j hp ha
  simp_all

-- If true candidate is present and valid alternative differs at a first
-- position, the selected alternative cannot maximize the validated set.
theorem maximal_cannot_first_differ (truth alt : Answers) (j : Nat)
    (different : firstDiff truth alt j)
    (sound : (∀ i, i < j → truth i = alt i) →
      alt j = true → truth j = true)
    (maximal : ¬ lexGreater truth alt) : False := by
  apply maximal
  obtain ⟨ht, ha⟩ := true_first_divergence truth alt j different sound
  exact ⟨j,different.1,ht,ha⟩

-- Actual deterministic repeat preserves the true first result.
theorem same_key_same_truth {Key : Type} (sat : Key → Prop)
    (a b : Key) (yes : Key → Bool) (eqKey : a=b)
    (h : yes a=true ↔ sat a) :
    yes b=true ↔ sat b := by
  subst b
  exact h

#print axioms true_first_divergence
#print axioms validated_not_above_truth
#print axioms maximal_cannot_first_differ
#print axioms same_key_same_truth
end Z1262
