import Std
namespace R3541

theorem ordered_caps (m last h b L : Nat)
    (hm : m ≤ last) (hl : last ≤ 2^h) (hp : h*b ≤ L) :
    m^b ≤ 2^L := by
  calc
    m^b ≤ last^b := Nat.pow_le_pow_left hm _
    _ ≤ (2^h)^b := Nat.pow_le_pow_left hl _
    _ = 2^(h*b) := (Nat.pow_mul 2 h b).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hp

theorem paid_stage (m last h b L n t : Nat)
    (hm : m ≤ last) (hl : last ≤ 2^h) (hp : h*b ≤ L)
    (ht : t≤2^(m^b)) :
    t≤(n+2)^(2^L) := by
  calc
    t≤2^(m^b) := ht
    _≤2^(2^L) := Nat.pow_le_pow_right (by decide) (ordered_caps m last h b L hm hl hp)
    _≤(n+2)^(2^L) := Nat.pow_le_pow_left (by omega) _

/-- A finite chain with no claim about correctness between selected lengths. -/
theorem chained_pow (u v k a : Nat) (hstep : u^k≤v) (ha : a≤k)
    (hu : 1≤u) : u^a≤v :=
  Nat.le_trans (Nat.pow_le_pow_right hu ha) hstep

theorem shifted_stage (m b K next : Nat)
    (h : m^(b+1)≤next) (hK : K≤m) : K*m^b≤next := by
  calc
    K*m^b≤m*m^b := Nat.mul_le_mul_right _ hK
    _=m^(b+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    _≤next := h

#print axioms ordered_caps
#print axioms paid_stage
#print axioms chained_pow
#print axioms shifted_stage
end R3541
