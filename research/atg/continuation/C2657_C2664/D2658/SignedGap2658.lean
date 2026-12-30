import Std
namespace D2658

def halve : Nat→Int→Int
  | 0,c=>c
  | k+1,c=>halve k (c/2)

theorem halve_stabilizes (k:Nat) (c:Int)
    (hlo:-(2:Int)^k≤c) (hhi:c<(2:Int)^k) :
    halve k c=0 ∨ halve k c = -1 := by
  induction k generalizing c with
  | zero=>
    simp only [Int.pow_zero] at hlo hhi
    simp only [halve]
    omega
  | succ k ih=>
    rw [Int.pow_succ] at hlo hhi
    change halve k (c/2)=0 ∨ halve k (c/2) = -1
    exact ih _ (by omega) (by omega)

theorem signed_carry_bound (s c u:Int) (h0:0≤s)
    (hc0:-s≤c) (hc1:c≤s) (hu0:-s≤u) (hu1:u≤s) :
    -s≤(c+u)/2 ∧ (c+u)/2≤s := by omega

theorem signed_carry_bit (c u:Int) :
    c+u = (c+u)%2 + 2*((c+u)/2) := by omega

#print axioms halve_stabilizes
#print axioms signed_carry_bound
#print axioms signed_carry_bit
end D2658
