import Init
namespace Z2331

theorem copyStage (m L : Nat) :
    1 + m*(2*L+3) + 1 + m*L + 1 + m + 1 = 3*m*L+4*m+4 := by
  have h1 : m*(2*L) = 2*(m*L) := Nat.mul_left_comm m 2 L
  have h2 : 3*m*L = 3*(m*L) := Nat.mul_assoc 3 m L
  rw [Nat.mul_add,h1,h2]
  omega

def clockLen : Nat → Nat → Nat
  | _,0 => 1
  | m,k+1 => m*clockLen m k

theorem clockLen_pow (m k : Nat) : clockLen m k = m^k := by
  induction k with
  | zero => simp [clockLen]
  | succ k ih => rw [clockLen,ih,Nat.pow_succ,Nat.mul_comm]

theorem finalClockTime_eq (prep B : Nat) : prep+B+1 = prep+1+B := by omega

theorem exactBit (bit : Bool) : (if bit then (2:Nat) else 1)/2 = (if bit then 1 else 0) := by
  cases bit <;> decide

theorem traceRowAddress (header R T j : Nat) (hj : j<R) :
    header+T*R+j < header+(T+1)*R+1 := by
  rw [Nat.add_mul]
  omega

theorem frameAddress (p L j : Nat) (h : j<L) :
    p+L+1+j < p+2*L+1 := by omega

#print axioms copyStage
#print axioms clockLen_pow
#print axioms finalClockTime_eq
#print axioms exactBit
#print axioms traceRowAddress
#print axioms frameAddress
end Z2331
