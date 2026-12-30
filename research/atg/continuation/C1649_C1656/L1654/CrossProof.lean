import Std

namespace L1654

theorem left_case {X Y : Type} (L : X → Prop) (R : Y → Prop)
    (q : X → Prop)
    (a : (¬ ∃ x, L x ∧ q x) ∨ (¬ ∃ y, R y))
    (b : (¬ ∃ x, L x ∧ ¬ q x) ∨ (¬ ∃ y, R y)) :
    (¬ ∃ x, L x) ∨ (¬ ∃ y, R y) := by
  classical
  rcases a with ha|ha
  · rcases b with hb|hb
    · apply Or.inl
      rintro ⟨x,hx⟩
      by_cases hq : q x
      · exact ha ⟨x,hx,hq⟩
      · exact hb ⟨x,hx,hq⟩
    · exact Or.inr hb
  · exact Or.inr ha

theorem right_case {X Y : Type} (L : X → Prop) (R : Y → Prop)
    (q : Y → Prop)
    (a : (¬ ∃ x, L x) ∨ (¬ ∃ y, R y ∧ q y))
    (b : (¬ ∃ x, L x) ∨ (¬ ∃ y, R y ∧ ¬ q y)) :
    (¬ ∃ x, L x) ∨ (¬ ∃ y, R y) := by
  classical
  rcases a with ha|ha
  · exact Or.inl ha
  · rcases b with hb|hb
    · exact Or.inl hb
    · apply Or.inr
      rintro ⟨y,hy⟩
      by_cases hq : q y
      · exact ha ⟨y,hy,hq⟩
      · exact hb ⟨y,hy,hq⟩

theorem pure_pivot {V : Type} (left right : V → Prop) (disj : ∀ v, left v → ¬right v)
    (v : V) (hl : left v) (hr : right v) : False :=
  disj v hl hr

theorem relative_mux {X B : Type} (L : X → Prop) (T : B → Prop)
    (q : X → Bool) (f g : X → B)
    (hf : ∀ x, L x → q x = true → T (f x))
    (hg : ∀ x, L x → q x = false → T (g x))
    (x : X) (hx : L x) : T (if q x then f x else g x) := by
  cases h:q x <;> simp [h,hf x hx,hg x hx]

theorem equality_rectangle {X : Type} (a b : X) (ne : a ≠ b)
    (L R : X → Prop) (la : L a) (rb : R b)
    (accept : ∀ x y, L x → R y → x = y) : False :=
  ne (accept a b la rb)

#print axioms left_case
#print axioms right_case
#print axioms pure_pivot
#print axioms relative_mux
#print axioms equality_rectangle
end L1654
