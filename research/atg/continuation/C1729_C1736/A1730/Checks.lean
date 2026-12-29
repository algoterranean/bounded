import Std
namespace A1730
inductive Circuit where
  | leaf : Nat → Circuit
  | conj : Circuit → Circuit → Circuit
  | disj : Circuit → Circuit → Circuit
def eval (a : Nat → Bool) : Circuit → Bool
  | .leaf i => a i
  | .conj l r => eval a l && eval a r
  | .disj l r => eval a l || eval a r

theorem monotone (a b : Nat → Bool) (C : Circuit)
    (h : ∀ i, a i = true → b i = true) :
    eval a C = true → eval b C = true := by
  induction C with
  | leaf i => exact h i
  | conj l r hl hr =>
      simp only [eval, Bool.and_eq_true]
      exact fun ⟨h₁,h₂⟩ => ⟨hl h₁,hr h₂⟩
  | disj l r hl hr =>
      simp only [eval, Bool.or_eq_true]
      exact fun h₁ => h₁.elim (fun p => Or.inl (hl p)) (fun p => Or.inr (hr p))

theorem unavailable_leaf (a b : Nat → Bool) (C : Circuit)
    (ha : eval a C = true) (hb : eval b C = false) :
    ∃ i, a i = true ∧ b i = false := by
  classical
  by_cases hx : ∃ i, a i = true ∧ b i = false
  · exact hx
  have hn := hx
  have h : ∀ i, a i = true → b i = true := by
    intro i hi
    cases he : b i
    · exact False.elim (hn ⟨i,hi,he⟩)
    · rfl
  have hc := monotone a b C h ha
  rw [hb] at hc
  contradiction

theorem dual_label (s : Bool) : (!s) = true ↔ s = false := by
  cases s <;> decide

theorem no_self_fixed : ¬ ∃ s : Bool, s = !s := by
  intro ⟨s,h⟩
  cases s <;> contradiction

end A1730
