import Std
namespace A2029
def Inc {V : Type} (R : V → V → Prop) (v : V) : Prop := ∃ w, R v w
theorem complete_cut {V : Type} (R B : V → V → Prop)
 (rs : ∀ x y, R x y → R y x)
 (cover : ∀ x y, x ≠ y → R x y ∨ B x y) :
 (∀ x, Inc R x → Inc B x) ∨ (∀ x, Inc B x → Inc R x) := by
  classical
  by_cases h : ∀ x, Inc R x → Inc B x
  · exact Or.inl h
  · right
    have rex : ∃ r, Inc R r ∧ ¬Inc B r := by
      apply Classical.byContradiction
      intro hnone
      apply h
      intro v hv
      apply Classical.byContradiction
      intro hn
      exact hnone ⟨v,hv,hn⟩
    obtain ⟨r, hr, hnbr⟩ := rex
    intro b hb
    by_cases hbr : Inc R b
    · exact hbr
    · have hne : r ≠ b := by
        intro eq
        exact hnbr (eq.symm ▸ hb)
      rcases cover r b hne with he | he
      · exact False.elim (hbr ⟨r, rs r b he⟩)
      · exact False.elim (hnbr ⟨b, he⟩)
theorem affine_coeff_equal (a b t : Bool)
 (ha : Bool.xor t a = false) (hb : Bool.xor t b = false) : a = b := by
  cases a <;> cases b <;> cases t <;> simp_all [Bool.xor]
theorem exact_one_lift {A : Type} {B : Type}
 (F : A → Prop) (J : B → Prop) (bridge : A → B → Prop)
 (b : B) (hj : J b) (hb : ∀ a, F a → bridge a b) :
 ∀ a, F a ↔ ∃ x, F a ∧ J x ∧ bridge a x := by
  intro a
  constructor
  · intro ha
    exact ⟨b, ha, hj, hb a ha⟩
  · intro h
    obtain ⟨_, ha, _, _⟩ := h
    exact ha
#print axioms complete_cut
#print axioms affine_coeff_equal
#print axioms exact_one_lift
end A2029
