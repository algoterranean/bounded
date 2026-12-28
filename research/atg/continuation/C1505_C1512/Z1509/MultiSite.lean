import Std
namespace Z1509
theorem adjacentAdjust (x y k : Int) : (x+k)+(y-k)=x+y := by omega
theorem adjacentAdjustOther (x y k : Int) : (x-k)+(y+k)=x+y := by omega
theorem oddPathAdjust (x y z k : Int) : (x+k)+(y-k)+(z+k)=x+y+z+k := by omega
theorem dualPrimeSpan (a b u v x : Int) (h : a*u+b*v=1) :
    a*(u*x)+b*(v*x)=x := by
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, h, Int.one_mul]
theorem twoCutBlockCounts (q k n : Nat) (h:k≤n) :
    q*k+(n-k)+k=q*k+n := by omega
#print axioms adjacentAdjust
#print axioms adjacentAdjustOther
#print axioms oddPathAdjust
#print axioms dualPrimeSpan
#print axioms twoCutBlockCounts
end Z1509
