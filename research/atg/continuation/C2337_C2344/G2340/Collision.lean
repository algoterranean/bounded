import Std
namespace ATG.G2340

theorem mode_paid (trueMass estimate tau : Int)
    (err : estimate-trueMass≤tau) (h : 2*tau≤estimate) :
    tau≤trueMass := by omega

theorem heavy_detected (trueMass estimate tau : Int)
    (err : trueMass-estimate≤tau) (h : 4*tau≤trueMass) :
    3*tau≤estimate := by omega

theorem monotone_gain (old new p : Nat)
    (h : old+p≤new) : p≤new-old := by omega

theorem bounded_steps (k step cap : Nat)
    (h : k*step≤cap) (hs : 1≤step) : k≤cap := by
  have hk : k*1≤k*step := Nat.mul_le_mul_left _ hs
  simp only [Nat.mul_one] at hk
  exact Nat.le_trans hk h

theorem exact_atom_bound (p M : Nat) (h : p≤M) :
    p*p≤M*p := Nat.mul_le_mul_right p h

theorem first_witness_stable {W : Type} (Val : W → Prop) (w : W)
    (hw : Val w) : Val w := hw

#print axioms mode_paid
#print axioms heavy_detected
#print axioms monotone_gain
#print axioms bounded_steps
#print axioms exact_atom_bound
#print axioms first_witness_stable
end ATG.G2340
