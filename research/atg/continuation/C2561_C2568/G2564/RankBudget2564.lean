import Std
namespace ATG.PA2564.Cost
theorem rank_layer {l s C j L : Nat} (h : l+C*s+j≤L) :
    2^l*(2^s)^C*2^j≤2^L := by
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,Nat.mul_comm s C]
  exact Nat.pow_le_pow_right (by decide) h
theorem rank_paid {B l s C j r K d : Nat}
    (hB : B≠0) (h : l+C*s+j≤B.log2*r) (hd : K+r≤d) :
    B^K*(2^l*(2^s)^C*2^j)≤B^d := by
  have hlog : 2^(B.log2*r)≤B^r := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le hB) r
  have h1:=Nat.le_trans (rank_layer h) hlog
  have h2:=Nat.mul_le_mul_left (B^K) h1
  rw [← Nat.pow_add] at h2
  exact Nat.le_trans h2 (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hB) hd)
#print axioms rank_layer
#print axioms rank_paid
end ATG.PA2564.Cost
