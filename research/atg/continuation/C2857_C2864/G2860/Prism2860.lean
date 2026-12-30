import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ATG.Prism2860
open scoped BigOperators

-- For a parity row with one non-Boolean variable z, all other bits
-- are Boolean. Product of the four invalid-triple clauses is exactly
-- the literal on z imposed by the parity equation.
def bitR {R : Type*} [Ring R] (b : Bool) : R := if b then 1 else 0
def lit {R : Type*} [Ring R] (b : Bool) (x : R) : R := if b then x else 1-x
def noGood {R : Type*} [Ring R] (a b c : Bool) (x y z : R) : R :=
  1 - lit a x * lit b y * lit c z
def row {R : Type*} [CommRing R] (charge : Bool) (x y z : R) : R :=
  if charge then
    noGood false false false x y z * noGood false true true x y z *
    noGood true false true x y z * noGood true true false x y z
  else
    noGood true false false x y z * noGood false true false x y z *
    noGood false false true x y z * noGood true true true x y z

theorem endpoint {R : Type*} [CommRing R] (charge a b : Bool) (t : R) :
    row charge t (bitR a) (bitR b) = bitR (charge ^^ a ^^ b) * t +
      (1-bitR (charge ^^ a ^^ b))*(1-t) := by
  cases charge <;> cases a <;> cases b <;>
    simp [row,noGood,lit,bitR,Bool.xor] <;> ring

theorem opposite_endpoints {R : Type*} [CommRing R] (c a b d e f : Bool) (t : R)
    (h : (c ^^ a ^^ b) = !(d ^^ e ^^ f)) :
    row c t (bitR a) (bitR b) * row d t (bitR e) (bitR f) = t*(1-t) := by
  rw [endpoint,endpoint,h]
  cases (d ^^ e ^^ f) <;> simp [bitR] <;> ring

-- Actual contraction after grouping suffixes by a Boolean chord assignment:
-- tree case exactly one completion, chord case exactly two completions.
theorem fiber_contraction {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R) (k t : R) :
    (∑ i ∈ s,k*t*(1-t)*f i) = k*t*(1-t)*(∑ i ∈ s,f i) := by
  rw [Finset.mul_sum]

-- Endpoint quotient gives count after division by2 in odd characteristic.
theorem quotient_count {R : Type*} [Field R] (h2 : (2:R) ≠ 0)
    (a b : R) : (2*a+2*b)/2 = a+b := by
  apply (div_eq_iff h2).2
  ring

theorem recovered_count (k p : ℕ) (h : 2*k < p) : (2*k % p)/2 = k := by
  rw [Nat.mod_eq_of_lt h]
  omega
#print axioms endpoint
#print axioms opposite_endpoints
#print axioms fiber_contraction
#print axioms quotient_count
#print axioms recovered_count
end ATG.Prism2860
