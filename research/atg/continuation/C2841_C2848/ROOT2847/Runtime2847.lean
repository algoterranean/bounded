import Std
namespace Runtime2847

def iter (H : Nat → Nat) (s : Nat) : Nat → Nat
 | 0 => s
 | n+1 => H (iter H s n)

theorem iter_step (H : Nat → Nat) (s i : Nat) (h : ∀ n, n ≤ H n) :
    iter H s i ≤ iter H s (i+1) := h _

theorem iter_monotone (H : Nat → Nat) (s i r : Nat)
    (hH : ∀ n, n ≤ H n) (hir : i ≤ r) : iter H s i ≤ iter H s r := by
  induction r with
  | zero =>
      have h : i=0 := by omega
      rw [h]
      exact Nat.le_refl _
  | succ r ih =>
      by_cases hi : i≤r
      · exact Nat.le_trans (ih hi) (iter_step H s r hH)
      · have h : i=r+1 := by omega
        subst i; exact Nat.le_refl _

theorem stage_account (H actual : Nat → Nat) (s r : Nat)
    (mono : ∀ x y, x ≤ y → H x ≤ H y)
    (base : actual 0 ≤ s)
    (step : ∀ i, i < r → actual (i+1) ≤ H (actual i)) :
    ∀ i, i ≤ r → actual i ≤ iter H s i := by
  intro i
  induction i with
  | zero => intro _; exact base
  | succ i ih =>
    intro hi
    exact Nat.le_trans (step i (by omega)) (mono _ _ (ih (by omega)))

theorem clock_of_small_elapsed (tau d n : Nat) (h : tau ≤ 2^d) :
    tau ≤ (n+2)^d := by
  exact Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

theorem all_rounds_clocked (H actual : Nat → Nat) (s r d : Nat)
    (mono : ∀ x y, x ≤ y → H x ≤ H y)
    (grow : ∀ n, n ≤ H n)
    (base : actual 0 ≤ s)
    (step : ∀ i, i < r → actual (i+1) ≤ H (actual i))
    (hbudget : iter H s r ≤ 2^d) :
    ∀ i n, i≤r → actual i ≤ (n+2)^d := by
  intro i n hi
  apply clock_of_small_elapsed
  exact Nat.le_trans (stage_account H actual s r mono base step i hi)
    (Nat.le_trans (iter_monotone H s i r grow hi) hbudget)

#print axioms iter_step
#print axioms iter_monotone
#print axioms stage_account
#print axioms clock_of_small_elapsed
#print axioms all_rounds_clocked
end Runtime2847
