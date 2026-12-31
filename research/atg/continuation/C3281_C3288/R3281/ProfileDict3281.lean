import Std
namespace ATG.ProfileDict3281

theorem update_sum (xs ys : List Nat) (a b : Nat)
    (h : a < b) :
    (xs ++ [a] ++ ys).sum < (xs ++ [b] ++ ys).sum := by
  induction xs with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [List.cons_append,List.sum_cons]
    omega

theorem sum_cap (xs : List Nat) (P : Nat) (h : ∀ z ∈ xs, z ≤ P) :
    xs.sum ≤ xs.length*P := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hb := ih (fun z hz => h z (by simp [hz]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem context_budget (f : Nat → Nat) (S C P : Nat)
    (rise : ∀ i, i<S → f i < f (i+1))
    (cap : f S ≤ C*P) :
    S ≤ C*P := by
  have h : ∀ j, j≤S → j+f 0≤f j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := rise j (by omega)
      omega
  have hh := h S (Nat.le_refl _)
  omega

theorem no_better_forces_truth {T Q W : Type}
    (feasible : T → Prop) (score : T → Nat)
    (No : T → Q → Prop) (Val : Q → W → Prop)
    (t : T)
    (repair : ∀ q w, No t q → Val q w →
      ∃ v, feasible v ∧ score t < score v)
    (max_ : ¬ ∃ v, feasible v ∧ score t < score v) :
    ∀ q, No t q → ∀ w, ¬Val q w := by
  intro q hq w hw
  exact max_ (repair q w hq hw)

theorem monotone_mask_context_bound (d t : Nat) :
    t*(d+1)+1 = t*d+t+1 := by
  simp [Nat.mul_add,Nat.mul_one]

#print axioms update_sum
#print axioms sum_cap
#print axioms context_budget
#print axioms no_better_forces_truth
#print axioms monotone_mask_context_bound
end ATG.ProfileDict3281
