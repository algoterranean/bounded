import Std

-- Abstract finite-height monotone-map argument; Boolean cube rank is
-- number of one bits. Native specialization remains external mathematics.
def steps {A : Type} (f : A → A) (bottom : A) : Nat → A
  | 0 => bottom
  | n+1 => f (steps f bottom n)

theorem finite_monotone_fixed
    {A : Type} (rel : A → A → Prop) (bottom : A)
    (f : A → A) (rank : A → Nat) (k : Nat)
    (bot : ∀ x, rel bottom x)
    (mono : ∀ x y, rel x y → rel (f x) (f y))
    (strict : ∀ x y, rel x y → x ≠ y → rank x < rank y)
    (bounded : ∀ x, rank x ≤ k) : ∃ x, f x = x := by
  classical
  apply Classical.byContradiction
  intro nofix
  have ne : ∀ x, f x ≠ x := by
    intro x h
    exact nofix ⟨x,h⟩
  have asc : ∀ n, rel (steps f bottom n) (steps f bottom (n+1)) := by
    intro n
    induction n with
    | zero => exact bot (f bottom)
    | succ n ih => exact mono _ _ ih
  have grows : ∀ n, n ≤ rank (steps f bottom n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt : rank (steps f bottom n) < rank (steps f bottom (n+1)) :=
        strict _ _ (asc n) (by
          intro hh
          exact ne (steps f bottom n) hh.symm)
      omega
  have h1 := grows (k+1)
  have h2 := bounded (steps f bottom (k+1))
  omega

theorem bool_flip_no_fixed (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

theorem dual_negative_table_covers
    {F W C : Type} (κ : F → C) (valid : F → W → Prop)
    (menu negative : C → Prop)
    (covered : ∀ f, (¬ ∃ w, valid f w) → menu (κ f))
    (chosen : ∀ f, menu (κ f) → (negative (κ f) ↔ ¬ ∃ w, valid f w))
    (sound : ∀ f, negative (κ f) → ¬ ∃ w, valid f w) :
    ∀ f, negative (κ f) ↔ ¬ ∃ w, valid f w := by
  intro f
  exact ⟨sound f,fun hn => (chosen f (covered f hn)).mpr hn⟩

#print axioms finite_monotone_fixed
#print axioms bool_flip_no_fixed
#print axioms dual_negative_table_covers
