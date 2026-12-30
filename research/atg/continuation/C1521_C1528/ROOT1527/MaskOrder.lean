import Lean
namespace Root1527
def Sub {α : Type} (I J : α → Prop) : Prop := ∀ x, I x → J x
theorem strict_split {α δ : Type}
    (R : δ → δ → Prop) (Q : (α → Prop) → δ)
    (order : ∀ I J, R (Q I) (Q J) ↔ Sub J I)
    (I : α → Prop) (j : α) (missing : ¬ I j) :
    R (Q (fun x => I x ∨ x = j)) (Q I) ∧
      ¬ R (Q I) (Q (fun x => I x ∨ x = j)) := by
  constructor
  · apply (order _ _).mpr
    intro x h
    exact Or.inl h
  · intro h
    have h' := (order _ _).mp h j (Or.inr rfl)
    exact missing h'
theorem masks_distinct {α δ : Type}
    (R : δ → δ → Prop) (refl : ∀ d, R d d) (Q : (α → Prop) → δ)
    (order : ∀ I J, R (Q I) (Q J) ↔ Sub J I)
    (I J : α → Prop) (h : Q I = Q J) :
    ∀ x, I x ↔ J x := by
  have hIJ : R (Q I) (Q J) := h ▸ refl (Q I)
  have hJI : R (Q J) (Q I) := h ▸ refl (Q I)
  intro x
  constructor
  · exact (order J I).mp hJI x
  · exact (order I J).mp hIJ x
theorem all_mask_lower {α δ : Type}
    (R : δ → δ → Prop) (Q : (α → Prop) → δ)
    (order : ∀ I J, R (Q I) (Q J) ↔ Sub J I)
    (I : α → Prop) : R (Q (fun _ => True)) (Q I) := by
  apply (order _ _).mpr
  intro _ _
  trivial
end Root1527
namespace Root1527
theorem quadratic_rate : (32 : Nat) * 5^8 < 8^8 := by decide
theorem span_inclusion {α : Type} (I J : α → Prop)
    (h : Sub J I) (a : α → Prop) (ha : Sub a J) : Sub a I := by
  intro x hx
  exact h x (ha x hx)
theorem strict_meet_split {δ : Type} (R : δ → δ → Prop)
    (x y meet : δ) (h : R meet x) (hx : ¬ R x y)
    (trans : ∀ u v w, R u v → R v w → R u w)
    (hy : R meet y) : R meet x ∧ ¬ R x meet := by
  refine ⟨h, ?_⟩
  intro h'
  exact hx (trans x meet y h' hy)
end Root1527
