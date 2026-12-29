import Std
namespace D1874
-- Any closed linear combination of zero coordinates remains zero.
def linCoord (p : Nat) (xs : List (Nat × Nat)) : Nat :=
  match xs with
  | [] => 0
  | (a,x)::rest => (a*x + linCoord p rest) % p

theorem zero_coordinates (p : Nat) (xs : List (Nat × Nat))
    (h : ∀ z ∈ xs, z.2 = 0) : linCoord p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons z rest ih =>
    have hz := h z (by simp)
    have hr : ∀ z ∈ rest, z.2 = 0 := by
      intro z hz'
      exact h z (by simp [hz'])
    simp [linCoord, hz, ih hr]

-- Abstract span members include each chosen generator and every member is a combination.
theorem support_exact (generators members : List Nat)
    (hin : ∀ x ∈ generators, x ∈ members)
    (hspan : (∀ x ∈ generators, x = 0) → ∀ y ∈ members, y = 0) :
    (∀ x ∈ generators, x = 0) ↔ (∀ y ∈ members, y = 0) := by
  exact ⟨hspan, fun h x hx => h x (hin x hx)⟩

def run (step : σ → α → σ) (s : σ) : List α → σ
  | [] => s
  | a::as => run step (step s a) as

theorem same_state_future (step : σ → α → σ) (s t : σ)
    (h : s = t) (as : List α) : run step s as = run step t as := by
  rw [h]

theorem shared_choice_preserves_tuple (left : σ → α → σ) (right : τ → α → τ)
    (s t : σ) (u v : τ) (hs : s = t) (hu : u = v) (choice : α) :
    (left s choice, right u choice) = (left t choice, right v choice) := by
  rw [hs, hu]

theorem outside_if_winning (inBudget positive passed : Prop) [Decidable positive]
    (complete : inBudget → passed) (noFalseNeg : ¬positive → passed)
    (winning : ¬passed) : ¬inBudget ∧ positive := by
  refine ⟨fun h => winning (complete h), ?_⟩
  by_cases h : positive
  · exact h
  · exact False.elim (winning (noFalseNeg h))

#print axioms zero_coordinates
#print axioms support_exact
#print axioms same_state_future
#print axioms shared_choice_preserves_tuple
#print axioms outside_if_winning
end D1874
