import Std
namespace R3517

/-- Adjacent change in any Boolean sequence. No monotonicity premise. -/
def boundary (f : Nat → Bool) (l r : Nat) : Nat :=
  if h : l + 1 < r then
    let m := (l+r)/2
    if f m then boundary f l m else boundary f m r
  else l
termination_by r-l
decreasing_by all_goals simp_wf; omega

theorem boundary_exact (f : Nat → Bool) (l r : Nat)
    (hlr : l < r) (hl : f l = false) (hr : f r = true) :
    let x := boundary f l r
    l ≤ x ∧ x+1 ≤ r ∧ f x = false ∧ f (x+1) = true := by
  rw [boundary]
  split
  next h =>
    simp only
    let m := (l+r)/2
    have h1 : l < m := by dsimp [m]; omega
    have h2 : m < r := by dsimp [m]; omega
    by_cases hm : f m = true
    · simp only [show f ((l+r)/2) = true from hm, if_true]
      have ih := boundary_exact f l m h1 hl hm
      dsimp [m] at ih
      exact ⟨ih.1, Nat.le_trans ih.2.1 (by omega), ih.2.2⟩
    · have hm0 : f m = false := by cases h : f m <;> simp_all
      simp only [show f ((l+r)/2) = false from hm0, Bool.false_eq_true, if_false]
      have ih := boundary_exact f m r h2 hm0 hr
      dsimp [m] at ih
      exact ⟨Nat.le_trans (by omega) ih.1, ih.2⟩
  next h =>
    have he : l+1=r := by omega
    exact ⟨Nat.le_refl _, by omega, hl, by rw [he]; exact hr⟩
termination_by r-l
decreasing_by all_goals simp_wf; omega

/-- The prefix oracle's adjacent change is a *least* witness, not just a
    witnessed solution. -/
theorem least_from_edge (p : Nat → Prop) (f : Nat → Bool) (x : Nat)
    (heval : ∀ z, f z = true ↔ ∃ y, y < z ∧ p y)
    (h0 : f x = false) (h1 : f (x+1) = true) :
    p x ∧ ∀ y, y < x → ¬p y := by
  have hx : ¬∃ y, y < x ∧ p y := by
    intro h
    have := (heval x).2 h
    simp_all
  obtain ⟨y, hy, hp⟩ := (heval (x+1)).1 h1
  have hyx : y=x := by
    by_cases h : y=x
    · exact h
    · exact False.elim (hx ⟨y, by omega, hp⟩)
  subst y
  exact ⟨hp, fun y hy hp => hx ⟨y,hy,hp⟩⟩

theorem least_in_window (p : Nat → Prop) (f : Nat → Bool) (u : Nat)
    (heval : ∀ z, z ≤ u+1 → (f z = true ↔ ∃ y, y < z ∧ y ≤ u ∧ p y))
    (hw : ∃ y, y ≤ u ∧ p y) :
    ∃ x, x≤u ∧ p x ∧ ∀ y, y<x → ¬p y := by
  have h0 : f 0 = false := by
    cases h : f 0 <;> simp_all
  have h1 : f (u+1) = true := by
    apply (heval _ (Nat.le_refl _)).2
    obtain ⟨y,hy,hp⟩ := hw
    exact ⟨y,by omega,hy,hp⟩
  have h := boundary_exact f 0 (u+1) (by omega) h0 h1
  let x := boundary f 0 (u+1)
  have hx : x≤u := by dsimp [x]; omega
  have hno : ¬ ∃ y, y<x ∧ y≤u ∧ p y := by
    intro hyes
    have he := (heval x (by omega)).2 hyes
    have hf : f x = false := h.2.2.1
    simp_all
  have he := (heval (x+1) (by omega)).1 h.2.2.2
  obtain ⟨y,hy,hyu,hp⟩ := he
  have heq : y=x := by
    by_cases hn : y=x
    · exact hn
    · exact False.elim (hno ⟨y,by omega,hyu,hp⟩)
  subst y
  exact ⟨x,hx,hp,fun y hy hp' => hno ⟨y,hy,by omega,hp'⟩⟩

/-- Open-predicate replacement on a bounded box transfers an existential. -/
theorem exists_replacement {α β : Type} (P Q : α → β → Prop)
    (guard : α → β → Prop) (a : α)
    (h : ∀ b, guard a b → (P a b ↔ Q a b)) :
    (∃ b, guard a b ∧ P a b) ↔ (∃ b, guard a b ∧ Q a b) := by
  constructor <;> intro h0 <;> obtain ⟨b,hb,hp⟩ := h0
  · exact ⟨b,hb,(h b hb).1 hp⟩
  · exact ⟨b,hb,(h b hb).2 hp⟩

theorem all_replacement {α β : Type} (P Q : α → β → Prop)
    (guard : α → β → Prop) (a : α)
    (h : ∀ b, guard a b → (P a b ↔ Q a b)) :
    (∀ b, guard a b → P a b) ↔ (∀ b, guard a b → Q a b) := by
  constructor <;> intro h0 b hb
  · exact (h b hb).1 (h0 b hb)
  · exact (h b hb).2 (h0 b hb)

#print axioms boundary_exact
#print axioms least_from_edge
#print axioms least_in_window
#print axioms exists_replacement
#print axioms all_replacement
end R3517
