import Std
namespace D1922

-- Finite menu paths: actual transition occurs among each state's enumerated children.
inductive MenuPath (menu : σ → List σ) : σ → Nat → σ → Prop
  | nil (s : σ) : MenuPath menu s 0 s
  | cons {s t u : σ} {k : Nat} : t ∈ menu s → MenuPath menu t k u → MenuPath menu s (k+1) u

def iterate (step : σ → σ) (s : σ) : Nat → σ
  | 0 => s
  | k+1 => iterate step (step s) k

theorem actual_path_in_tree (menu : σ → List σ) (step : σ → σ)
    (cover : ∀ s, step s ∈ menu s) (s : σ) (k : Nat) :
    MenuPath menu s k (iterate step s k) := by
  induction k generalizing s with
  | zero => exact MenuPath.nil s
  | succ k ih =>
    exact MenuPath.cons (cover s) (ih (step s))

theorem actual_witness_menu (val : α → Prop) (actual : α) (menu : List α)
    (h : actual ∈ menu) (v : val actual) : ∃ x ∈ menu, val x := ⟨actual,h,v⟩

theorem global_first_repetition (first current : Nat) (valid : Prop)
    (firstPass : first = current → valid → False) (h : valid) : first ≠ current := by
  intro he
  exact firstPass he h

theorem lex_rank_flip (lead block a b : Nat) (ha : a < block) :
    lead+a < lead+block+b := by omega

#print axioms actual_path_in_tree
#print axioms actual_witness_menu
#print axioms global_first_repetition
#print axioms lex_rank_flip
end D1922
