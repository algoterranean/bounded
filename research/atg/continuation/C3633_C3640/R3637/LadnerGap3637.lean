import Std
namespace R3637

def anchor (B a : Nat) := 2^((B+2)^a)
def gapEnd (B : Nat) := 2^(2^B)

theorem anchor_power_before_gap (B a k : Nat)
    (h : (B+2)^a*k < 2^B) : (anchor B a)^k < gapEnd B := by
  unfold anchor gapEnd
  rw [←Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) h

theorem active_in_cut_is_old (G : Nat → Bool) (B a k n : Nat)
    (hgap : ∀ m, B<m → m≤gapEnd B → G m = false)
    (hpower : (B+2)^a*k < 2^B) (hn : n≤(anchor B a)^k)
    (ha : G n = true) : n≤B := by
  apply Nat.le_of_not_gt
  intro hb
  have h := hgap n hb (Nat.le_of_lt (Nat.lt_of_le_of_lt hn
    (anchor_power_before_gap B a k hpower)))
  rw [h] at ha
  contradiction

/-- Once a mismatch is below the permanently fixed stage, later guard
extensions cannot change it. This is the finite diagonal invariant. -/
theorem frozen_error (g h : Nat → Bool) (sat : α → Bool) (len : α → Nat)
    (alg : α → Bool) (x : α) (t : Nat) (hx : len x<t)
    (hf : ∀ n<t, g n=h n) (he : alg x ≠ (g (len x) && sat x)) :
    alg x ≠ (h (len x) && sat x) := by
  rw [←hf _ hx]
  exact he

theorem frozen_reduction_error (g h : Nat → Bool) (sat : α → Bool) (len : α → Nat)
    (red : α → α) (x : α) (t : Nat) (hy : len (red x)<t)
    (hf : ∀ n<t, g n=h n)
    (he : sat x ≠ (g (len (red x)) && sat (red x))) :
    sat x ≠ (h (len (red x)) && sat (red x)) := by
  rw [←hf _ hy]
  exact he

end R3637
#print axioms R3637.anchor_power_before_gap
#print axioms R3637.active_in_cut_is_old
#print axioms R3637.frozen_error
#print axioms R3637.frozen_reduction_error
