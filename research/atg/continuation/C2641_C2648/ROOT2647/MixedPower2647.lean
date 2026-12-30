import Mathlib.Data.Nat.GCD.Basic
namespace MixedPower2647

theorem mixed_product {a b n : Nat} (h : Nat.Coprime a b)
    (ha : a ∣ n) (hb : b ∣ n) : a*b ∣ n :=
  h.mul_dvd_of_dvd_of_dvd ha hb

theorem mixed_powers (k j n : Nat) (h₂ : 2^k ∣ n) (h₃ : 3^j ∣ n) :
    2^k * 3^j ∣ n := by
  have hc : Nat.Coprime 2 3 := by decide
  exact mixed_product ((hc.pow_left k).pow_right j) h₂ h₃

theorem mixed_powers_zero (k j n : Nat) (h₂ : 2^k ∣ n) (h₃ : 3^j ∣ n)
    (amb : n < 2^k * 3^j) : n = 0 := by
  by_contra hn
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  exact (not_le_of_gt amb) (Nat.le_of_dvd hpos (mixed_powers k j n h₂ h₃))

#print axioms mixed_product
#print axioms mixed_powers
#print axioms mixed_powers_zero
end MixedPower2647
