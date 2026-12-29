import Std
namespace Z2379
def S (k : Nat) := 2+2*k*k+6*k
theorem macroDiff (k : Nat) : S (k+1)=S k+(4*k+8) := by
  unfold S
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega
theorem capBound (T : Nat) (h : 1≤T) : S T ≤ 10*T*T := by
  unfold S
  have h1 : T≤T*T := by
    calc
      T = T*1 := by simp
      _ ≤ T*T := Nat.mul_le_mul_left T h
  have h2 : 1≤T*T := Nat.le_trans h h1
  have e : 10*T*T=10*(T*T) := Nat.mul_assoc 10 T T
  rw [e, Nat.mul_assoc 2 T T]
  omega
theorem lowerCap (T : Nat) : T≤S T := by
  unfold S
  omega
theorem boundaryStrict (k : Nat) : S k < S (k+1) := by
  rw [macroDiff]
  omega
theorem splitPow (b j : Nat) :
    b^(j/2)*b^((j+1)/2)=b^j := by
  rw [← Nat.pow_add]
  congr 1
  omega
theorem reverseCap (T U x : Nat) (h : T≤U) :
    min T (min U x)=min T x := by
  omega
theorem firstTerminalTransfer (first : Nat) (rows : Nat→Bool)
    (h : ∀ k<first, rows k=false) (last : rows first=true)
    (k : Nat) (hk : k<first) : rows k=false ∧ rows first=true :=
  ⟨h k hk,last⟩
#print axioms macroDiff
#print axioms capBound
#print axioms lowerCap
#print axioms boundaryStrict
#print axioms splitPow
#print axioms reverseCap
#print axioms firstTerminalTransfer
end Z2379
