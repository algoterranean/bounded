import Mathlib.Data.Fin.Basic
namespace ROOT3591
abbrev Ans (n : Nat) := Fin n → Bool
def samePrefix (x y : Ans n) (i : Fin n) : Prop :=
  ∀ j, j.val < i.val → x j = y j
def betterAt (x y : Ans n) (i : Fin n) : Prop :=
  samePrefix x y i ∧ x i = false ∧ y i = true
def best (F : Ans n → Prop) (x : Ans n) : Prop :=
  F x ∧ ∀ y, F y → ∀ i, ¬betterAt x y i

/-- Soundness of a YES answer plus feasibility of correct YES extensions forces
every lexicographically maximal feasible transcript to be the true transcript. -/
theorem best_correct (F : Ans n → Prop) (q : Ans n → Fin n → Bool)
    (x : Ans n) (hx : best F x)
    (sound : ∀ y, F y → ∀ i, y i = true → q y i = true)
    (extend : ∀ y, F y → ∀ i, q y i = true →
      ∃ z, F z ∧ samePrefix y z i ∧ z i = true) :
    ∀ i, x i = q x i := by
  intro i
  cases h : x i
  · cases hq : q x i
    · rfl
    · obtain ⟨z,hz,hp,hi⟩ := extend x hx.1 i hq
      exact False.elim (hx.2 z hz i ⟨hp,h,hi⟩)
  · rw [sound x hx.1 i h]

/-- Chronological truth values depend only on previously answered queries. -/
theorem correct_unique (q : Ans n → Fin n → Bool)
    (hdep : ∀ x y i, samePrefix x y i → q x i = q y i)
    (x y : Ans n) (hx : ∀ i, x i = q x i) (hy : ∀ i, y i = q y i) :
    x = y := by
  funext i
  have H : ∀ k : Nat, ∀ j : Fin n, j.val = k → x j = y j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      rw [hx j, hy j]
      apply hdep
      intro l hl
      exact ih l.val (by omega) l rfl
  exact H i.val i rfl

/-- A selector bit witnesses either accepting verifier, never both. -/
def signed (P Q : X → Prop) (a : Bool × X) : Prop :=
  if a.1 then P a.2 else Q a.2

theorem signed_unique_pos (P Q : X → Prop)
    (v : X) (hv : P v) (hu : ∀ w, P w → w = v) (hn : ∀ w, ¬Q w) :
    signed P Q (true,v) ∧ ∀ a, signed P Q a → a = (true,v) := by
  refine ⟨hv, ?_⟩
  rintro ⟨b,w⟩ h
  cases b
  · exact False.elim (hn w h)
  · have e := hu w h
    subst w
    rfl

theorem signed_unique_neg (P Q : X → Prop)
    (v : X) (hv : Q v) (hu : ∀ w, Q w → w = v) (hn : ∀ w, ¬P w) :
    signed P Q (false,v) ∧ ∀ a, signed P Q a → a = (false,v) := by
  refine ⟨hv, ?_⟩
  rintro ⟨b,w⟩ h
  cases b
  · have e := hu w h
    subst w
    rfl
  · exact False.elim (hn w h)

#print axioms best_correct
#print axioms correct_unique
#print axioms signed_unique_pos
#print axioms signed_unique_neg
end ROOT3591
