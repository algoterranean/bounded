import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace ATG.DP2868
open scoped BigOperators

-- Czerner-compatible univariate coefficient representation; gamma for (x,
-- not x) clause resolution at a fixed arbitrary assignment of other vars.
def gamma {R : Type*} [CommRing R] (a0 a1 a3 : R) : R :=
  -a3*a1+a1+a0

theorem resolution_gamma {R : Type*} [CommRing R] (A B K : R) :
    gamma (A+K) (-A) B = A*B+K := by
  unfold gamma
  ring

theorem sum_resolution {R : Type*} [CommRing R]
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → R) (b : κ → R) (k : R) :
    gamma ((∑ i ∈ s,a i)+k) (-(∑ i ∈ s,a i)) (∑ j ∈ t,b j) =
      (∑ i ∈ s,∑ j ∈ t,a i*b j)+k := by
  rw [resolution_gamma]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

-- Cleanup δ sends degree6→3 and degree2→1; x^4,x^3 also→x^3.
def delta {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 a6 x : R) : R :=
  a0+(a1+a2)*x+(a3+a4+a6)*x^3

theorem cleanup_positive {R : Type*} [CommRing R] (a x : R) :
    delta a (-2*a) a 0 0 0 x = (1-x)*a := by
  unfold delta
  ring

theorem cleanup_negative {R : Type*} [CommRing R] (a x : R) :
    delta 0 0 0 0 0 a x = x^3*a := by
  unfold delta
  ring

theorem cleanup_taut {R : Type*} [CommRing R] (a x : R) :
    delta 0 0 0 a (-a) 0 x = 0 := by
  unfold delta
  ring

theorem cleanup_linear {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 a6 b0 b1 b2 b3 b4 b6 x : R) :
    delta (a0+b0) (a1+b1) (a2+b2) (a3+b3) (a4+b4) (a6+b6) x =
      delta a0 a1 a2 a3 a4 a6 x+delta b0 b1 b2 b3 b4 b6 x := by
  unfold delta
  ring

-- Local exact forbidden tuple pairing: opposite required bits gives one
-- cross-pair resolvent, identical required bits none.
def paired (a b t : Bool) : Nat := if t != a && (!t != b) then 1 else 0
theorem pair_unique (a b : Bool) :
    paired a b false + paired a b true = if a != b then 1 else 0 := by
  cases a <;> cases b <;> decide

theorem projected_forbidden (a b : Bool) :
    (¬ ∃ t : Bool, t=a ∧ t=b) ↔ a != b := by
  cases a <;> cases b <;> simp

#print axioms resolution_gamma
#print axioms sum_resolution
#print axioms cleanup_positive
#print axioms cleanup_negative
#print axioms cleanup_taut
#print axioms cleanup_linear
#print axioms pair_unique
#print axioms projected_forbidden
end ATG.DP2868
