import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
namespace D2658

def staircase (R u:Int) : Nat→Int
  | 0=>0
  | n+1=>staircase R u n + (u+(n:Int))*R^n

-- Denominator constant is a short word when R=2^(2*w).
theorem geometric_staircase (R u:Int) (n:Nat) :
    (1-R)^2*staircase R u n =
      u+(1-u)*R-(u+(n:Int))*R^n+(u+(n:Int)-1)*R^(n+1) := by
  induction n with
  | zero=>simp [staircase];ring
  | succ n ih=>
    rw [staircase,mul_add,ih]
    push_cast
    rw [show n+1+1=n+2 by omega,pow_succ R (n+1),pow_succ R n]
    ring

-- The real padded tail is paired repeated parent fields in base B.
theorem multiply_pair (B d:Int) (j:Nat) :
    d*B^(2*j)+d*B^(2*j+1)=(1+B)*d*(B^2)^j := by
  rw [pow_succ,←pow_mul]
  ring

-- Exact common expression operations on rational numerators.
theorem sum_fraction (d e x y a b:Int) (hx:d*x=a) (hy:e*y=b) :
    (d*e)*(x+y)=e*a+d*b := by
  rw [←hx,←hy];ring

theorem mul_fraction (d e x y a b:Int) (hx:d*x=a) (hy:e*y=b) :
    (d*e)*(x*y)=a*b := by
  rw [←hx,←hy];ring

#print axioms geometric_staircase
#print axioms multiply_pair
#print axioms sum_fraction
#print axioms mul_fraction
end D2658
