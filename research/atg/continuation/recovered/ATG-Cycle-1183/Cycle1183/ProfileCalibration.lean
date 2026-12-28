import Std
set_option autoImplicit false
namespace Cycle1183
def it (G : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => G (it G b k)
theorem it_add (G : Nat → Nat) (b j k : Nat) :
    it G b (j+k) = it G (it G b j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G (it G b (j+k)) = G (it G (it G b j) k)
    rw [ih]
theorem it_mono (G : Nat → Nat) (mono : ∀ a b, a ≤ b → G a ≤ G b)
    (a b k : Nat) (h : a ≤ b) : it G a k ≤ it G b k := by
  induction k with
  | zero => exact h
  | succ k ih => exact mono _ _ ih
theorem it_double (G : Nat → Nat) (growth : ∀ x, 2*x ≤ G x)
    (b k : Nat) : 2^k*b ≤ it G b k := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    simp only [it,Nat.pow_succ]
    calc
      2^k * 2 * b = 2 * (2^k*b) := by ac_rfl
      _ ≤ 2 * it G b k := Nat.mul_le_mul_left 2 ih
      _ ≤ G (it G b k) := growth _
theorem shifted_window (G : Nat → Nat) (b k j budget : Nat)
    (h : it G b (j+k) ≤ budget) :
    it G (it G b j) k ≤ budget := by
  rw [← it_add]
  exact h
theorem exponential_obstruction (G : Nat → Nat) (b : Nat)
    (second : 2^b < G (G b)) :
    ¬ it G b 2 ≤ 2^b := by
  change ¬ G (G b) ≤ 2^b
  omega
theorem domination_iterations (G H : Nat → Nat)
    (mono : ∀ a b, a ≤ b → G a ≤ G b) (r : Nat)
    (dom : ∀ b, H b ≤ it G b r) (b k : Nat) :
    it H b k ≤ it G b (k*r) := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    simp only [it,Nat.succ_mul]
    calc
      H (it H b k) ≤ it G (it H b k) r := dom _
      _ ≤ it G (it G b (k*r)) r := it_mono G mono _ _ _ ih
      _ = it G b (k*r+r) := (it_add G b (k*r) r).symm
#print axioms it_add
#print axioms it_mono
#print axioms it_double
#print axioms shifted_window
#print axioms exponential_obstruction
#print axioms domination_iterations
end Cycle1183
