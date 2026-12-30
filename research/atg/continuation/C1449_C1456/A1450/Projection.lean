import Std
theorem weightedProjection (u v a b : Int) (h : u * a + v * b = 1)
    (ha : a = 0) (hb : b = 0) : False := by simp [ha,hb] at h
theorem projectionSplit (x y z : Int) (h : x + y + z = 1) (hz : z = 0) :
    x+y=1 := by omega
theorem reverseAdd (a b c d u : Int) :
    u*(a*c+b*d) = (u*a)*c+(u*b)*d := by
  rw [Int.mul_add,Int.mul_assoc,Int.mul_assoc]
theorem reverseMul (a b u : Int) : u*(a*b) = (u*a)*b := by
  rw [Int.mul_assoc]
#print axioms reverseAdd
#print axioms projectionSplit
