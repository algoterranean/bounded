import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.Uniform3196
open scoped BigOperators

/-- Direct projector displacement, independent of prime and powers. -/
theorem displacement {S:Type*}[Ring S](D R E V P:S)(h:D*P=P*D):
    (D*R-P)*E*V = -P*(1-D*R)*E*V+(D-P*D)*R*E*V := by
  noncomm_ring

/-- Exact one-step telescoping; iterate p times. -/
theorem telescope_step {S:Type*}[Ring S](F C L:S)(m:Nat):
    F*C^(m+1)-L^(m+1)*F =
      (F*C^m-L^m*F)*C+L^m*(F*C-L*F) := by
  rw [pow_succ C,pow_succ L]
  noncomm_ring

/-- Exact factor of D^p−D in its longer power defect, in any commutative
    ring. Instantiate q=p−1,b=p−3,r=p−2. -/
theorem power_factor {R:Type*}[CommRing R](x:R)(b q r:Nat):
    x^(b+1+r*q)-x^(b+1)=
      (x^(q+1)-x)*(∑ j∈Finset.range r,x^(b+j*q)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,mul_add,←ih]
    simp only [Nat.succ_mul,pow_add,pow_one]
    ring

/-- The p terms after subtracting the first displacement combine the
    coefficient for j=0, rather than introducing an extra rank-c term. -/
theorem absorb_first {R:Type*}[AddCommGroup R](x y z:R):
    x+y+z-z=x+y := by abel

#print axioms displacement
#print axioms telescope_step
#print axioms power_factor
#print axioms absorb_first
end ATG.Uniform3196
