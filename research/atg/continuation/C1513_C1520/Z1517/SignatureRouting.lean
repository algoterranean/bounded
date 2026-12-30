import Std
namespace Z1517

theorem actualSignature {A B : Type} [DecidableEq B] (x : A) (f : A → B)
    (b : B) (h : f x = b) : (if f x = b then (1 : Nat) else 0) = 1 := by
  simp [h]

theorem factorRectangle (l r : Int) : 1*l*(1*r)=l*r := by simp

theorem splitProduct (l0 l1 m0 m1 d e : Int) :
    (l0+d*l1)*(m0+e*m1) =
      l0*m0 + e*(l0*m1) + d*(l1*m0) + (d*e)*(l1*m1) := by
  simp only [Int.add_mul, Int.mul_add]
  ac_rfl

theorem omittedWordDivisible (p v h : Nat) (z : Int) (hh : h≤v) :
    (p : Int)^h ∣ (p : Int)^v * z := by
  refine ⟨(p : Int)^(v-h)*z, ?_⟩
  rw [← Int.mul_assoc, ← Int.pow_add]
  have hsum : h+(v-h)=v := by omega
  rw [hsum]

theorem splitCongruence (l0 l1 m0 m1 d : Int) :
    d ∣ (l0+d*l1)*(m0+d*m1)-l0*m0 := by
  refine ⟨l0*m1+l1*m0+d*(l1*m1), ?_⟩
  rw [splitProduct]
  simp only [Int.mul_add]
  calc
    l0*m0+d*(l0*m1)+d*(l1*m0)+d*d*(l1*m1)-l0*m0 =
      d*(l0*m1)+d*(l1*m0)+d*d*(l1*m1) := by omega
    _ = d*(l0*m1)+d*(l1*m0)+d*(d*(l1*m1)) := by ac_rfl

#print axioms actualSignature
#print axioms factorRectangle
#print axioms splitProduct
#print axioms omittedWordDivisible
#print axioms splitCongruence
end Z1517
