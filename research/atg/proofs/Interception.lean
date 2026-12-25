import Std
/- Arithmetic checks only. No transition table or SAT reduction formalized. -/
namespace ATGInterception
theorem startup (x p y g s : Int) (pos : 1 ≤ s)
    (h : -g ≤ x-p ∧ x-p ≤ g) (k : -s ≤ p-y ∧ p-y ≤ s) :
    let u := if y > x then x+1 else if y < x then x-1 else x
    0-(g+s-1) ≤ u-y ∧ u-y ≤ g+s-1 := by
  dsimp
  split <;> try split
  all_goals omega
theorem launch (x p b g : Nat) (h : x≤b) (k : p≤b) (r : 2*b≤g) :
    x+p≤g := by omega
theorem trip (x p b g dx s : Nat) (h : x+b≤g) (k : p≤b) (r : dx+1≤s) :
    x+dx+p≤g+s-1 := by omega
theorem release (x p d g : Nat) (travel : x+p≤g) (hold : d≤g) :
    max (x+p) d ≤ g := by omega
theorem intercept (v f g w l j a : Nat) (held : l≤g) (emitted : a≤j) :
    f+max 1 (v-w) ≤ f+g+j+max 1 (v-w-l-a) := by omega
theorem earlier (s t b p v : Nat) (order : s≤t) (rate : p≤b+(t-s)) :
    s+max 1 (v-b) ≤ t+max 1 (v-p) := by omega
theorem sweeps (d h : Nat) : (d+h+2)^2=(d+2)^2+2*h*(d+2)+h^2 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_assoc 2 h d, Nat.mul_comm h d]
  omega
#print axioms startup
#print axioms launch
#print axioms trip
#print axioms release
#print axioms intercept
#print axioms earlier
#print axioms sweeps
end ATGInterception
