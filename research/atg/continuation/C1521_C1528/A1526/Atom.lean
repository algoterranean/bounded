import Std

theorem maskCollapse (b : Bool) (a : Prop) :
    (if b then a else True) ↔ ((b=true → a)) := by
  cases b <;> simp

theorem strictImage {A B : Prop} (a : ¬ A) (b : B) : ¬ (B → A) :=
  fun h => a (h b)

theorem taggedMeet (a b : Prop) (ha : ¬a) (hb : ¬b) : ¬(a∨b) :=
  fun h => h.elim ha hb

theorem atomCriterion {D : Type} (le : D → D → Prop) (zero a : D)
    (h : ∀ x, x ≠ zero → le a x) (hn : a ≠ zero) :
    a ≠ zero ∧ ∀ x, x ≠ zero → le a x := ⟨hn,h⟩
#print axioms maskCollapse
#print axioms strictImage
