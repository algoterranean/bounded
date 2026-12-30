import Std
namespace ROOT1407

theorem two_round_refuter {Z : Type} (Q1 Q2 : Z → Prop)
    (mark : Prop) (first_valid_implies_mark : ∀ z, Q1 z → mark)
    (mark_blocks_second : mark → ∀ z, ¬Q2 z) :
    ∀ z1 z2, ¬Q1 z1 ∨ ¬Q2 z2 := by
  classical
  intro z1 z2
  by_cases h : Q1 z1
  · exact Or.inr (mark_blocks_second (first_valid_implies_mark z1 h) z2)
  · exact Or.inl h

theorem marker_assignment_preserves_old {A : Type} [DecidableEq A]
    (old : List A) (y : A) (b : Bool) (fresh : y ∉ old) :
    ∀ a ∈ old, (b && decide (a = y)) = false := by
  intro a ha
  have hne : a ≠ y := fun he => fresh (he ▸ ha)
  simp [hne]

theorem pointer_strict_length (t L : Nat) (h : t < L) (q : Nat)
    (hq : q ≤ t) : q < L :=
  Nat.lt_of_le_of_lt hq h

theorem no_short_pointer (t L : Nat) (h : t < L) : ¬ L ≤ t :=
  Nat.not_le_of_lt h

#print axioms two_round_refuter
#print axioms marker_assignment_preserves_old
#print axioms pointer_strict_length
#print axioms no_short_pointer
end ROOT1407
