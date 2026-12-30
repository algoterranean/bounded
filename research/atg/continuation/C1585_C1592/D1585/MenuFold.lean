import Std
namespace ATG.PaperII.MenuFold1585
/-- Eligibility supplies an actual correct verdict on that raw key,
not merely that the raw key was queried on a discarded branch. -/
theorem eligible_verdict (b : Bool) (Sat : Prop)
    (yesEligible : b=true → Sat) (noSafe : b=false → ¬Sat) :
    (b=true ∧ Sat) ∨ (b=false ∧ ¬Sat) := by
  cases h:b
  · exact Or.inr ⟨rfl,noSafe h⟩
  · exact Or.inl ⟨rfl,yesEligible h⟩

/-- Either verdict passes when correct, even a later different challenge. -/
theorem covered_terminal (b : Bool) (Sat Valid : Prop)
    (h : (b=true ∧ Sat) ∨ (b=false ∧ ¬Sat))
    (challenge : Valid → Sat) :
    (b=true ∧ Sat) ∨ (b=false ∧ ¬Valid) := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h.1,fun w=>h.2 (challenge w)⟩

/-- An invalid-challenge guard and a genuine witness on another branch
cannot coexist at the same raw terminal under the absolute guard. -/
theorem guard_collision {W : Type} (Val : W → Prop)
    (neg : ∀ w, ¬Val w) (w : W) (pos : Val w) : False := neg w pos

/-- Fixed finite levels of a bounded branching list. -/
theorem branching_bound (p m n : Nat) (h : m ≤ p) (k : n ≤ m*p) :
    n ≤ p*p := Nat.le_trans k (Nat.mul_le_mul_right p h)

#print axioms eligible_verdict
#print axioms covered_terminal
#print axioms guard_collision
end ATG.PaperII.MenuFold1585
