import Std
namespace Z1533
theorem nonzeroSplit (a b : Int) (h : a+b≠0) : a≠0 ∨ b≠0 := by
  by_cases ha : a=0
  · right
    intro hb
    exact h (by simp [ha,hb])
  · exact Or.inl ha

theorem nonzeroProduct (a b : Int) (h : a*b≠0) : a≠0 ∧ b≠0 := by
  constructor
  · intro ha
    exact h (by simp [ha])
  · intro hb
    exact h (by simp [hb])

theorem pairedFactor (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by ac_rfl

theorem pairedSum (a b c d : Int) :
    (a+b)*(c+d)=a*c+a*d+b*c+b*d := by
  simp only [Int.add_mul, Int.mul_add]
  ac_rfl

theorem positiveSquare (x : Nat) (h : x≠0) : x*x>0 := by
  exact Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero h)

theorem nonzeroLowResidue (x m : Nat) (h : x<m) (hn : x≠0) : x % m≠0 := by
  rw [Nat.mod_eq_of_lt h]
  exact hn

#print axioms nonzeroSplit
#print axioms nonzeroProduct
#print axioms pairedFactor
#print axioms pairedSum
#print axioms positiveSquare
#print axioms nonzeroLowResidue
end Z1533
