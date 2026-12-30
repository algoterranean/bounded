import Std
namespace C1157

-- Finite conjunction/disjunction product identity, central to safe disjunct choice.
theorem grid_choice {I J : Type} (A : I → Prop) (B : J → Prop)
    (h : ∀ i j, A i ∨ B j) : (∀ i, A i) ∨ (∀ j, B j) := by
  classical
  by_cases ha : ∀ i, A i
  · exact Or.inl ha
  · have he : ∃ i, ¬ A i := Classical.not_forall.mp ha
    obtain ⟨i,hi⟩ := he
    exact Or.inr fun j => (h i j).resolve_left hi

theorem preserve_target {I J : Type} {G : Prop} (A : I → Prop) (B : J → Prop)
    (grid : ∀ i j, A i ∨ B j)
    (left : (∀ i,A i) → G) (right : (∀ j,B j) → G) : G := by
  rcases grid_choice A B grid with l | r
  · exact left l
  · exact right r

-- Abstract nonderivability disjunct preservation.
theorem safe_choice (Left Right Root : Prop)
    (combine : Left → Right → Root) (hard : ¬ Root) :
    ¬ Left ∨ ¬ Right := by
  classical
  by_cases h : Left
  · exact Or.inr fun r => hard (combine h r)
  · exact Or.inl h

-- Padding imposes strict decrease on verifier queries.
theorem strictly_shorter (input sub pad : Nat)
    (hsub : sub < pad) (hpad : pad ≤ input) : sub < input :=
  Nat.lt_of_lt_of_le hsub hpad

theorem no_guard_if_bounded {N t : Nat} (short : N ≤ t)
    (p : Nat → Prop) (h : p N) : ¬ (∀ s, s ≤ t → ¬ p s) := by
  intro hno
  exact hno N short h

#print axioms grid_choice
#print axioms preserve_target
#print axioms safe_choice
#print axioms strictly_shorter
#print axioms no_guard_if_bounded
end C1157
