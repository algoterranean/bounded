import Std
namespace Z1819
theorem child_mass_bound (h n t S k lam : Nat)
    (hmin : t*n ≤ S) (hover : 2*k ≤ n)
    (hbad : S ≤ h+t*k+lam) :
    S ≤ 2*(h+lam) := by
  have ht := Nat.mul_le_mul_left t hover
  have hh : 2*(t*k) ≤ S := by
    exact Nat.le_trans (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht) hmin
  omega

theorem forest_mass (total roots children : Nat)
    (split : total = roots+children)
    (half : 2*children ≤ total) : total ≤ 2*roots := by omega

theorem count_from_mass (count minCost total roots : Nat)
    (hcost : count*minCost ≤ total)
    (hroot : total ≤ 2*roots) : count*minCost ≤ 2*roots :=
  Nat.le_trans hcost hroot

def product : List Nat → Nat
  | [] => 1
  | a :: xs => a * product xs

theorem marginal_joint_product (lengths : List Nat) :
    product (lengths.map (fun l => (2:Nat)^l)) = 2^lengths.sum := by
  induction lengths with
  | nil => simp [product]
  | cons a xs ih =>
    simp [product, ih, Nat.pow_add]

#print axioms child_mass_bound
#print axioms forest_mass
#print axioms count_from_mass
#print axioms marginal_joint_product
end Z1819
