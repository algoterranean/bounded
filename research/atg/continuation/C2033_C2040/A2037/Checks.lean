import Std
namespace A2037
theorem replay_exact {C : Type} (step : C → C) (actual chart : Nat → C)
 (h0 : actual 0 = chart 0)
 (ha : ∀ i, actual (i+1) = step (actual i))
 (hc : ∀ i, chart (i+1) = step (chart i)) :
 ∀ i, actual i = chart i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => rw [ha i, hc i, ih]
theorem live_cell {Cell Value : Type} [DecidableEq Cell]
 (old : Cell → Value) (write : Cell) (v : Value) (c : Cell)
 (h : c ≠ write) :
 (if c = write then v else old c) = old c := by simp [h]
theorem compatible_merge {Key Value : Type} (P R : Key → Prop)
 [DecidablePred P] (f g : Key → Value)
 (agree : ∀ k, P k → R k → f k = g k) :
 ∃ h : Key → Value, (∀ k, P k → h k = f k) ∧
 (∀ k, R k → h k = g k) := by
  refine ⟨fun k => if P k then f k else g k, ?_, ?_⟩
  · intro k hk
    simp [hk]
  · intro k hk
    by_cases hp : P k
    · simp [hp, agree k hp hk]
    · simp [hp]
theorem local_or_product (A C : Type) (okA : A → Prop) (okC : C → Prop)
 (a0 : ∃ a, okA a) (c0 : ∃ c, okC c)
 (litA : A → Prop) (litC : C → Prop) :
 (∃ a c, okA a ∧ okC c ∧ (litA a ∨ litC c)) ↔
 ((∃ a, okA a ∧ litA a) ∨ (∃ c, okC c ∧ litC c)) := by
  constructor
  · intro h
    obtain ⟨a,c,ha,hc,hl⟩ := h
    cases hl with
    | inl h => exact Or.inl ⟨a,ha,h⟩
    | inr h => exact Or.inr ⟨c,hc,h⟩
  · intro h
    cases h with
    | inl h =>
      obtain ⟨a,ha,hl⟩ := h
      obtain ⟨c,hc⟩ := c0
      exact ⟨a,c,ha,hc,Or.inl hl⟩
    | inr h =>
      obtain ⟨c,hc,hl⟩ := h
      obtain ⟨a,ha⟩ := a0
      exact ⟨a,c,ha,hc,Or.inr hl⟩
#print axioms replay_exact
#print axioms live_cell
#print axioms compatible_merge
#print axioms local_or_product
end A2037
