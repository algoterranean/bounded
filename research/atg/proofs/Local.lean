import Std

namespace TrackA.Local

-- The high cover tests itself at the lower horizon.
theorem filterCover {A : Type} (inList strong good : A → Prop)
    (high hit : A → A → Prop) (e : A)
    (covers : ∀ y, ∃ x, inList x ∧ ¬ high x y)
    (tests : ∀ x, ¬ high x e → strong x)
    (weaken : ∀ x, strong x → good x)
    (sound : ∀ x y, good x → ¬ hit x y)
    (complete : ∀ x y, strong y → ¬ hit x y → good x) :
    (∃ x, inList x ∧ ∀ y, inList y → ¬ hit x y) ∧
    (∀ x, (∀ y, inList y → ¬ hit x y) → good x) := by
  obtain ⟨a, ha, ta⟩ := covers e
  have sa := tests a ta
  exact ⟨⟨a, ha, fun y _ => sound a y (weaken a sa)⟩,
    fun x hx => complete x a sa (hx a ha)⟩

-- The syntactic tally implication cannot hold at a padded perfect row.
theorem noPure {A : Type} (pos : A → Prop) (serve : A → A → Prop) (e : A)
    (negative : ¬ pos e)
    (sound : ∀ a b, serve a b → pos b)
    (perfect : ∀ b, pos b → serve e b) :
    ¬ ((∃ b, ∀ a, ¬ serve a b) → ∃ b, (∀ a, ¬ serve a b) ∧ pos b) := by
  intro h
  obtain ⟨b, hb, pb⟩ := h ⟨e, fun a x => negative (sound a e x)⟩
  exact hb e (perfect b pb)

theorem horizon (i C : Nat) (hc : C ≤ i) :
    2*C*i^2 + 1 ≤ 4*i^3 + 3 := by
  have h := Nat.mul_le_mul_right (i^2) (Nat.mul_le_mul_left 2 hc)
  rw [Nat.mul_assoc 2 i, Nat.mul_comm i (i^2), ← Nat.pow_succ] at h
  change 2*C*i^2 ≤ 2*i^3 at h
  omega

-- From a represented checkpoint bitmap. The proof of the step is external.
theorem checkpoints (b : Nat → Bool) (g : Nat)
    (first : b 0 = true) (step : ∀ i, i < g → b i = true → b (i+1) = true) :
    b g = true := by
  induction g with
  | zero => exact first
  | succ g ih =>
    exact step g (Nat.lt_succ_self g) (ih (fun i hi => step i (Nat.lt_succ_of_lt hi)))

#print axioms filterCover
#print axioms noPure
#print axioms horizon
#print axioms checkpoints
end TrackA.Local
