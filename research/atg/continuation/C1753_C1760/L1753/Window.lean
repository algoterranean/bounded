import Std
namespace L1753

theorem gradeMono (A : Nat → Prop) (h : ∀ i j, i ≤ j → A i → A j)
    (a b : Nat) (hab : a ≤ b) (ha : ¬ A b) : ¬ A a := by
  intro x
  exact ha (h a b hab x)

theorem transfer (w : Nat) (negative : Prop) (covered : Nat → Prop)
    (window : negative → ∃ j, j ≤ w ∧ covered j) (b : Nat) (hb : w < b)
    (hn : negative) : ∃ j, j ≤ b ∧ covered j := by
  obtain ⟨j,hj,hc⟩ := window hn
  exact ⟨j, Nat.le_of_lt (Nat.lt_of_le_of_lt hj hb), hc⟩

theorem absentPreserved (oldExists newExists : Prop)
    (ec : newExists → oldExists) (h : ¬ oldExists) : ¬ newExists := by
  intro x
  exact h (ec x)

theorem boundedCutSafety (bad : Nat → Prop) (b j : Nat)
    (safe : ∀ i, i ≤ b → ¬ bad i) (h : j ≤ b) : ¬ bad j := safe j h

theorem freshNegative (A : Nat → Prop) (old : Nat → Prop)
    (oldCovered : ∀ x, old x → A x) (x : Nat) (h : ¬ A x) : ¬ old x := by
  intro hx
  exact h (oldCovered x hx)

#print axioms gradeMono
#print axioms transfer
#print axioms absentPreserved
#print axioms boundedCutSafety
#print axioms freshNegative
end L1753
