import Std
namespace Z1541

theorem slackAdd (a b c : Int) (h : b<c-a) : a+b<c := by omega

theorem annihilatorAdd (r x y : Int) (hx : r*x=0) (hy : r*y=0) :
    r*(x+y)=0 := by simp [Int.mul_add,hx,hy]

theorem annihilatorScale (r x a : Int) (h : r*x=0) :
    r*(x*a)=0 := by rw [← Int.mul_assoc,h,Int.zero_mul]

theorem nonzeroSumHasBranch (a b : Int) (h : a+b≠0) : a≠0 ∨ b≠0 := by
  by_cases h' : a=0
  · right
    intro hb
    exact h (by simp [h',hb])
  · exact Or.inl h'

theorem booleanSelect (g a b : Int) (h : g=0 ∨ g=1) :
    g*a+(1-g)*b= if g=1 then a else b := by
  rcases h with h | h <;> simp [h]

theorem affineProduct (a b c d x : Int) :
    (a*x+b)*(c*x+d)=a*c*x*x+(a*d+b*c)*x+b*d := by
  simp only [Int.add_mul, Int.mul_add]
  ac_rfl

#print axioms slackAdd
#print axioms annihilatorAdd
#print axioms annihilatorScale
#print axioms nonzeroSumHasBranch
#print axioms booleanSelect
#print axioms affineProduct
end Z1541
