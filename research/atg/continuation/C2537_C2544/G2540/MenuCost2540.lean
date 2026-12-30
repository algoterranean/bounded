import Std
namespace ATG.PA2540.Cost

theorem one_le_base_pow (n a : Nat) : 1≤(n+2)^a :=
  Nat.one_le_pow _ _ (by omega)

theorem count_pad {n a t : Nat} (ht : t≤(n+2)^a) :
    t+1≤(n+2)^(a+1) := by
  have hb := one_le_base_pow n a
  have hh := Nat.mul_le_mul_left ((n+2)^a) (show 2≤n+2 by omega)
  rw [Nat.pow_succ]
  omega

theorem padded_size {n a t : Nat} (ht : t≤(n+2)^a) :
    (t+1)*n+2≤(n+2)^(a+2) := by
  calc
    (t+1)*n+2 ≤ (t+1)*(n+2) := by rw [Nat.mul_add]; omega
    _ ≤ (n+2)^(a+1)*(n+2) := Nat.mul_le_mul_right _ (count_pad ht)
    _ = (n+2)^(a+2) := (Nat.pow_succ _ (a+1)).symm

theorem paid_horizon {n a t m d : Nat} (ht : t≤(n+2)^a)
    (hm : m≤(t+1)*n) (hd : d≤a) :
    (m+2)^d≤(n+2)^((a+2)*a) := by
  have h : m+2≤(n+2)^(a+2) := Nat.le_trans (by omega) (padded_size ht)
  have h1 := Nat.pow_le_pow_left h d
  rw [← Nat.pow_mul] at h1
  exact Nat.le_trans h1
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (a+2) hd))

theorem nat_le_two_pow (a : Nat) : a≤2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    have h : 1≤2^a := Nat.one_le_pow _ _ (by decide)
    omega

theorem menu_count (n a : Nat) :
    ((n+2)^a+1)*(2^a+1)*a≤(n+2)^(3*a+2) := by
  have hb : 2^a≤(n+2)^a := Nat.pow_le_pow_left (by omega) a
  have h1 : (n+2)^a+1≤(n+2)^(a+1) := count_pad (Nat.le_refl _)
  have h2 : 2^a+1≤(n+2)^(a+1) := count_pad hb
  have h3 : a≤(n+2)^a := Nat.le_trans (nat_le_two_pow a) hb
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [← Nat.pow_add,← Nat.pow_add] at h4
  have he : a+1+(a+1)+a=3*a+2 := by omega
  rwa [he] at h4

#print axioms count_pad
#print axioms padded_size
#print axioms paid_horizon
#print axioms menu_count
end ATG.PA2540.Cost
