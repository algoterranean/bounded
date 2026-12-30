import Std
namespace R2257

def affineCount (p h : Nat) (feasible : Bool) : Nat :=
  if feasible then p^h else 0

theorem power_coprime (p q h s : Nat) (hc : p.Coprime q) :
  (p^h).Coprime (q^s) := hc.pow h s

theorem nonzero_pow_residue (p q h s : Nat) (hc : p.Coprime q)
    (hq : 1<q^s) : p^h%(q^s) ≠ 0 := by
  intro z
  have dv : q^s ∣ p^h := Nat.dvd_of_mod_eq_zero z
  have eq := Nat.gcd_eq_right dv
  have co := (hc.pow h s).gcd_eq_one
  omega

theorem opposite_support (p q h s : Nat) (hc : p.Coprime q)
    (hq : 1<q^s) (f : Bool) :
  affineCount p h f%(q^s) ≠ 0 ↔ f=true := by
  cases f
  · simp [affineCount]
  · simpa [affineCount] using nonzero_pow_residue p q h s hc hq

theorem own_prime_cancellation (p h : Nat) (hh:0<h) :
    affineCount p h true % p=0 := by
  cases h with
  | zero=>omega
  | succ h=>simp [affineCount,Nat.pow_succ,Nat.mul_comm]

theorem affine_split (a b : Int) : a+b=0 ↔ a= -b := by omega

theorem translate_intersection (a b c : Int) : a+b=c ↔ a=c-b := by omega

theorem leaf_product (p a b : Nat) : p^a*p^b=p^(a+b) := by rw [Nat.pow_add]

theorem xor_row_repair (a r : Bool) : Bool.xor a (Bool.xor a r)=r := by
  cases a <;> cases r <;> decide

#print axioms power_coprime
#print axioms nonzero_pow_residue
#print axioms opposite_support
#print axioms own_prime_cancellation
#print axioms affine_split
#print axioms translate_intersection
#print axioms leaf_product
#print axioms xor_row_repair
end R2257
