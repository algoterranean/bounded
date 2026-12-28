import Std
namespace CycleZ1603
theorem step_double_bound (L c next : Nat) (hL : 2 ≤ L)
    (hnext : c*(L-1) ≤ next) : c*L ≤ 2*next := by
  have hle : L ≤ 2*(L-1) := by omega
  have hh := Nat.mul_le_mul_left c hle
  have hh' : c*L ≤ 2*(c*(L-1)) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh
  omega
theorem step_factor (L c next : Nat) (hL : 2 ≤ L)
    (hnext : c*(L-1) ≤ next) : (c/2)*L ≤ next := by
  have h1 : (c/2)*2 ≤ c := by omega
  have h2 : L ≤ 2*(L-1) := by omega
  calc
    (c/2)*L ≤ (c/2)*(2*(L-1)) := Nat.mul_le_mul_left _ h2
    _ = ((c/2)*2)*(L-1) := by rw [Nat.mul_assoc]
    _ ≤ c*(L-1) := Nat.mul_le_mul_right _ h1
    _ ≤ next := hnext
def noQ (submittedValid : Bool) : Bool := !submittedValid
theorem invalid_NO_pass : noQ false = true := rfl
theorem valid_NO_fails : noQ true = false := rfl
theorem duplicate_raw_same_verdict {Raw : Type} (code : Raw → Bool)
    (a b : Raw) (hab : a=b) : code a=code b := by rw [hab]
theorem union_exception (a b c den : Nat) (h : a+b+c < den) : 0 < den-(a+b+c) := by omega
#print axioms step_double_bound
#print axioms step_factor
#print axioms invalid_NO_pass
#print axioms valid_NO_fails
#print axioms duplicate_raw_same_verdict
#print axioms union_exception
end CycleZ1603
