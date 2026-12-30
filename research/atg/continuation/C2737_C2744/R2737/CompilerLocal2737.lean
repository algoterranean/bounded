import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace R2737

/-- Actual seed input embeds a block assignment via a fixed injection and fixed
    outside bits. The evaluator receives only the generated circuit code. -/
noncomputable def fill {B U : Type} [DecidableEq U] (j : B → U) (hj : Function.Injective j)
    (outside : U → Bool) (v : B → Bool) : U → Bool := by
  classical
  exact fun u => if h : ∃ b, j b = u then v (Classical.choose h) else outside u

theorem fill_project {B U : Type} [DecidableEq U] (j : B → U)
    (hj : Function.Injective j) (outside : U → Bool) (v : B → Bool) :
    (fun b => fill j hj outside v (j b)) = v := by
  classical
  funext b
  unfold fill
  split
  · rename_i h
    rw [hj (Classical.choose_spec h)]
  · rename_i h
    exact False.elim (h ⟨b,rfl⟩)

theorem paid_compiler_factor {B U Code : Type} [DecidableEq U]
    (j : B → U) (hj : Function.Injective j) (outside : U → Bool)
    (encode : (U → Bool) → Code) (eval : Code → Bool) (H : (B → Bool) → Bool)
    (hlocal : ∀ w, eval (encode w) = H (fun b => w (j b))) :
    ∀ v, eval (encode (fill j hj outside v)) = H v := by
  intro v
  rw [hlocal, fill_project]

/-- Distinct labels are unnecessary: one block at one legal label is enough. -/
theorem paid_compiler_not_hard {B U Code : Type} [DecidableEq U]
    (j : B → U) (hj : Function.Injective j) (outside : U → Bool)
    (encode : (U → Bool) → Code) (eval : Code → Bool) (H : (B → Bool) → Bool)
    (mismatch : ∃ v, eval (encode (fill j hj outside v)) ≠ H v) :
    ∃ w, eval (encode w) ≠ H (fun b => w (j b)) := by
  obtain ⟨v,hv⟩ := mismatch
  exact ⟨fill j hj outside v, by rw [fill_project]; exact hv⟩

/-- Equality in a disjoint product of block and outside bits transfers agreement
    exactly: sum over the same rows, no sampling loss or independent hard labels. -/
theorem sum_bounded (xs : List Nat) (k : Nat)
    (h : ∀ x ∈ xs, x ≤ k) : xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a : x ≤ k := h x (by simp)
    have b : xs.sum ≤ xs.length * k := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem average_slice (xs : List Nat) (k : Nat)
    (h : xs.length * k < xs.sum) : ∃ x ∈ xs, k < x := by
  classical
  by_contra hn
  have hh : ∀ x ∈ xs, x ≤ k := fun x hx => Nat.le_of_not_gt (fun h => hn ⟨x,hx,h⟩)
  exact (Nat.not_lt_of_ge (sum_bounded xs k hh)) h

#print axioms fill_project
#print axioms paid_compiler_factor
#print axioms paid_compiler_not_hard
#print axioms average_slice
end R2737
