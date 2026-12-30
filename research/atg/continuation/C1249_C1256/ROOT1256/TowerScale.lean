import Std
namespace Root1256
def tower : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => 2 ^ tower k x
theorem tower_monotone (k : Nat) {a b : Nat} (h : a ≤ b) : tower k a ≤ tower k b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [tower]
    exact Nat.pow_le_pow_right (by decide) ih
theorem tower_strict (k : Nat) {a b : Nat} (h : a < b) : tower k a < tower k b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [tower]
    exact Nat.pow_lt_pow_right (by decide) ih
theorem tower_add (k l x : Nat) : tower (k+l) x = tower k (tower l x) := by
  induction k with
  | zero => simp [tower]
  | succ k ih => rw [Nat.succ_add, tower, ih, tower]
theorem pad_payload (d e : Nat) (h : d < 2^e) :
    (2^e+d) % 2^e = d := by
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt h]
theorem scale_shift (d a x : Nat) (h : tower (a+1) x ≤ d) :
    tower a (2^x) ≤ d := by
  change tower a (tower 1 x) ≤ d
  rw [← tower_add a 1 x]
  exact h
#print axioms tower_monotone
#print axioms tower_strict
#print axioms tower_add
#print axioms pad_payload
#print axioms scale_shift
end Root1256
