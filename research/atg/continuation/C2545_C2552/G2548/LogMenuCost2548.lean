import MenuCost2540
namespace ATG.PA2548.Cost
open ATG.PA2540.Cost

theorem log_menu_count (n a : Nat) :
    ((n+2)^a+1)*((n+2)^a+1)*a≤(n+2)^(3*a+2) := by
  have h1 : (n+2)^a+1≤(n+2)^(a+1) := count_pad (Nat.le_refl _)
  have h3 : a≤(n+2)^a :=
    Nat.le_trans (nat_le_two_pow a) (Nat.pow_le_pow_left (by omega) a)
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h3
  rw [← Nat.pow_add,← Nat.pow_add] at h4
  have he : a+1+(a+1)+a=3*a+2 := by omega
  rwa [he] at h4

theorem canonical_count (n d : Nat) :
    ((n+2)^d+1)*(n+2+1)*d≤(n+2)^(2*d+3) := by
  have h1 : (n+2)^d+1≤(n+2)^(d+1) := count_pad (Nat.le_refl _)
  have h2 : n+2+1≤(n+2)^2 := by
    have ht:=Nat.mul_le_mul_left (n+2) (show 2≤n+2 by omega)
    rw [Nat.pow_two]
    omega
  have h3 : d≤(n+2)^d :=
    Nat.le_trans (nat_le_two_pow d) (Nat.pow_le_pow_left (by omega) d)
  have h4:=Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [← Nat.pow_add,← Nat.pow_add] at h4
  have he : d+1+2+d=2*d+3 := by omega
  rwa [he] at h4

#print axioms log_menu_count
#print axioms canonical_count
end ATG.PA2548.Cost
