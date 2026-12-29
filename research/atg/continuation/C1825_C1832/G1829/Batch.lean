import Std
namespace G1829

theorem mass_step (A B t P : Nat) (hA : A ≤ P) (hB : B ≤ (t+1)*A) :
    B ≤ (t+1)*P :=
  Nat.le_trans hB (Nat.mul_le_mul_left _ hA)

theorem cap_step (C t : Nat) : t*(C+1)+C = (t+1)*(C+1)-1 := by
  rw [Nat.add_mul]
  simp

theorem active_union {α : Type} (active : α → Bool) (s t : List α)
    (a b : Nat) (ha : (s.filter active).length ≤ a)
    (hb : (t.filter active).length ≤ b) :
    ((s++t).filter active).length ≤ a+b := by
  rw [List.filter_append, List.length_append]
  exact Nat.add_le_add ha hb

theorem transported_positive {F W : Type} (Val : F → W → Prop)
    (f : F) (Support : W → Prop) (lift : W → W)
    (ok : ∀ w, Support w → Val f (lift w))
    (w : W) (hw : Support w) : ∃ a, Val f a :=
  ⟨lift w, ok w hw⟩

#print axioms mass_step
#print axioms cap_step
#print axioms active_union
#print axioms transported_positive
end G1829
