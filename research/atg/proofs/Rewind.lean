import Std
/- Edition 27. These are scalar lemmas. Neither the table construction nor
   any complexity separation is asserted as a Lean theorem. -/
namespace ATGRewind

theorem restore (t W n : Nat) (ht : t ≤ W) (hn : 2*W ≤ n) :
    2*t+1 ≤ 6*n+3 := by omega

theorem threeBits (a : Nat) : (a+3+2)^2 = (a+2)^2+6*(a+3)+3 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  omega

theorem payAll (t W n E v : Nat) (ht : t ≤ W) (he : E ≤ 6*W+1)
    (hp : v ≤ W) (hn : 2*W ≤ n) : E+t+v ≤ 6*n+3 := by omega

theorem shifted (start t r cost tail append oldQ newQ : Nat)
    (h : start+r+tail ≤ newQ) (a : newQ+cost+t+append ≤ oldQ+r) :
    start+t+cost+tail+append ≤ oldQ := by omega

theorem exact (start t r tail Q : Nat)
    (h : start+r+tail ≤ Q) (a : t ≤ r) : start+t+tail ≤ Q := by omega

theorem remaining (a d v v' : Nat)
    (h3 : v' ≤ v) (h4 : a+d ≤ v) :
    a+d + (v'-(a+d)) + (v-max v' (a+d)) = v := by omega

theorem drop (d c rest : Nat) (h : c ≤ d) :
    c+min (d-c) rest = min d (c+rest) := by omega

theorem paired (a b d : Nat) (h : d ≤ b) : a+d+(b-d) = a+b := by omega

theorem survivors (n x : Nat) (h : 2*x < n) : 2*(x+1) ≤ n+1 := by omega

#print axioms restore
#print axioms threeBits
#print axioms payAll
#print axioms shifted
#print axioms exact
#print axioms remaining
#print axioms drop
#print axioms paired
#print axioms survivors
end ATGRewind
