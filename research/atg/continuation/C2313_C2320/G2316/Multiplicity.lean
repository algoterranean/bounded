import Std
namespace ATG.G2316

-- Local arithmetic for fixed-cutoff Taylor divisibility.
theorem taylor_surplus (S w h k : Nat) (hgap : S>w+k*h) :
  S-k*h>w := by omega

theorem coarse_deficit (S v n : Nat) (h : S>n*v) :
  S-n*v>0 := by omega

theorem multiplicity_count (D n h L e : Nat)
    (hp : L*e≤D*n*h) (hstep : e≥n) :
    L*n≤D*n*h := Nat.le_trans (Nat.mul_le_mul_left L hstep) hp

theorem row_count_monotonic (S T h k : Nat)
    (hle : T≤k*h) : S-k*h≤S-T := by omega

-- p-adic capacity inequality stable when the cutoff is shifted
-- by valuations from the other tensor factor.
theorem shifted_capacity (a b H t : Nat)
    (capacity : ∀ k : Nat, a*k≤b*k) :
    a*(H-t)≤b*(H-t) := capacity (H-t)

theorem replace_tensor_pair (a b c d : Nat) (h1 : a≤b) (h2 : c≤d) :
    a+c≤b+d := Nat.add_le_add h1 h2

#print axioms taylor_surplus
#print axioms coarse_deficit
#print axioms multiplicity_count
#print axioms row_count_monotonic
#print axioms shifted_capacity
#print axioms replace_tensor_pair
end ATG.G2316
