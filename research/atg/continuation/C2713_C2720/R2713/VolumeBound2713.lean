import ErrorMasks2713
namespace R2713

theorem volume_le (n r : Nat) : volume n r ≤ (n+1)^r := by
  induction n generalizing r with
  | zero => simp [volume]
  | succ n ih =>
    cases r with
    | zero => simpa [volume] using ih 0
    | succ r =>
      calc
        volume (n+1) (r+1) = volume n (r+1)+volume n r := rfl
        _ ≤ (n+1)^(r+1)+(n+1)^r := Nat.add_le_add (ih (r+1)) (ih r)
        _ = (n+2)*(n+1)^r := by rw [Nat.pow_succ,Nat.mul_comm ((n+1)^r),←Nat.succ_mul]
        _ ≤ (n+2)*(n+2)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (n+1+1)^(r+1) := by rw [Nat.pow_succ,Nat.mul_comm]

theorem tails_poly_bound (n r : Nat) : (tailMasks n r).length ≤ 2*(n+1)^r := by
  rw [tails_count]
  exact Nat.mul_le_mul_left _ (volume_le n r)
#print axioms volume_le
#print axioms tails_poly_bound
end R2713
