import Lean
namespace Root1511
theorem entropy_gap : (33 : Nat)^15 * 4^12 > 3^15 * 16^10 * 5^15 := by decide
theorem no_sum_only_gap : (33 : Nat)^3 < 6^3 * 16^2 := by decide
theorem total_precision : (6 : Nat)^14 > 48^5 := by decide
theorem one_prime_insufficient : (48 : Nat)^5 > 3^14 ∧ (48 : Nat)^5 > 2^14 := by decide
theorem bezout_units : (2 : Int)^14 * 14439697 + 3^14 * (-49463) = 1 := by decide
theorem both_unit_at_two_three : Int.gcd 14439697 6 = 1 ∧ Int.gcd (-49463) 6 = 1 := by decide
theorem scaled_total_precision : (6 : Nat)^4 > 768 := by decide
theorem scaled_each_below_l2 : (3 : Nat)^8 < 12288 ∧ (2 : Nat)^8 < 12288 := by decide
end Root1511
