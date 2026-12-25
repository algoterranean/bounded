import Std
/- Edition 25. Arithmetic only. No extraction or native compiler is axiomatized. -/
namespace ATGFrontier

theorem firstGap (x : Nat) :
    (x+3+2)^2 = (x+2)^2 + 6*(x+3) + 3 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  omega

theorem clippedReset (w m r : Nat) (hr : r ≤ w) :
    min w (min (2*w) m - r) = min w (m-r) := by omega

theorem clippedRun (w m r : Nat) :
    min (2*w) (m-r) - w = min w (m-r-w) := by omega

theorem counter (w a c : Nat) (ha : 0 < a) :
    2*w+2*w*(a-1)+c = 2*w*a+c := by
  rw [Nat.add_comm (2*w), ← Nat.mul_succ, show (a-1).succ = a by omega]

theorem paid (H δ d lead : Nat) (D Δ : Int) (h : d ≤ D)
    (pos : 0 < δ) (e : (H:Int)+Δ+δ+lead=2*d) :
    Δ < 2*D-H := by omega

theorem reserve (n r : Nat) (hn : 1 ≤ n) :
    n+(2*r*(n+1)+n+2) ≤ (3+6*(r+2))*n := by
  have h := Nat.mul_le_mul_left r hn
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at *
  omega

theorem deadline (x d : Nat) :
    (x+2)^2+(d+3)*(x+d+3) ≤ (x+d+3+2)^2 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  omega

theorem liftSlack (e c Q B a : Nat) (h : c ≤ e+B) (late : Q < c+a) :
    Q < e+(B+a) := by omega

theorem maskCount (k : Nat) : 1+k*(k-1) ≤ 1+k*k := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _

#print axioms firstGap
#print axioms clippedReset
#print axioms clippedRun
#print axioms counter
#print axioms paid
#print axioms reserve
#print axioms deadline
#print axioms liftSlack
#print axioms maskCount
end ATGFrontier
