import Std
namespace Z1547

theorem weightedEqual (a b c d : Nat) (h1 : a≤c) (h2 : b≤d)
    (h : a+b=c+d) : a=c ∧ b=d := by omega

theorem nonlinearSmaller (a b l : Nat) (ha : a>0) (hb : b>0)
    (h : a+b≤l) : a<l ∧ b<l := by omega

theorem balancedNoConstant (a b : Nat) (hb:b>0) (h:a=b) : a≠0 := by omega

theorem syndromeLift (a k c b t m : Int) (hk : k*(1-a)=1)
    (hm : m=k*(c+b*t)) : m=a*m+c+b*t := by
  have h1 : (1-a)*m=c+b*t := by
    rw [hm, ← Int.mul_assoc, Int.mul_comm (1-a) k, hk, Int.one_mul]
  rw [Int.sub_mul, Int.one_mul] at h1
  omega

theorem zeroSyndrome (a b t : Int) (h : b=0) : a+b*t=a := by simp [h]

theorem actualWeightedFixture (x y z : Bool)
    (h1 : x = ((!x) != y)) (h2 : y = ((!y) != x))
    (h3 : z = !(x && y)) : x=true ∧ y=true ∧ z=false := by
  revert h1 h2 h3
  cases x <;> cases y <;> cases z <;> decide

#print axioms weightedEqual
#print axioms nonlinearSmaller
#print axioms balancedNoConstant
#print axioms syndromeLift
#print axioms zeroSyndrome
#print axioms actualWeightedFixture
end Z1547
