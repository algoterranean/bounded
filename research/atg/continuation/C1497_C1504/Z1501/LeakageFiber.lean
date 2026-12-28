import Std

namespace Z1501

/-- One leaked target summary is enough to reconstruct a genuine output:
    extra spurious menu candidates cause no correctness problem. -/
theorem validMenu {S W : Type} (menu : List S) (actual : S) (decode : S → W)
    (valid : W → Prop) (hm : actual ∈ menu) (hv : valid (decode actual)) :
    ∃ s ∈ menu, valid (decode s) := by
  exact ⟨actual, hm, hv⟩

/-- Exact zero mean of the integer p-choice weight on equally sized classes,
    without asserting a finite field hypothesis. -/
theorem weightBalance (p k : Int) :
    k * (p - 1) + ((p - 1) * k) * (-1) = 0 := by
  rw [Int.mul_neg, Int.mul_one, Int.mul_comm (p-1) k]
  omega

/-- Adding the signed perturbation leaves the common unsigned fibre multiplier. -/
theorem signedWeightBalance (p k v u : Int) :
    (p*k)*v + (k*(p-1) + ((p-1)*k)*(-1))*u = (p*k)*v := by
  rw [weightBalance]
  simp

/-- Factoring a single genuine observable preserves the signed cancellation. -/
theorem observableWeightBalance (p k v u f : Int) :
    f * ((p*k)*v + (k*(p-1) + ((p-1)*k)*(-1))*u) = f*((p*k)*v) := by
  rw [signedWeightBalance]

/-- Product fibres partition the full tensor-power population exactly. -/
theorem tensorPopulation (m l k n : Nat) (h : k*l=m) :
    k^n * l^n = m^n := by
  rw [← Nat.mul_pow, h]

#print axioms validMenu
#print axioms weightBalance
#print axioms signedWeightBalance
#print axioms observableWeightBalance
#print axioms tensorPopulation
end Z1501
