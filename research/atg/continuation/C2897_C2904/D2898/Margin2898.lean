import Std
namespace ATG.HighSuccess2898
-- Integer cross-multiplied probability margin, no rational division.
theorem approximate_separates (a b q r : Nat)
    (hD : 0 < b) (hr : 0 < r)
    (hBad : 6*a ≤ b)
    (hError : 24*q*b ≤ 24*a*r+b*r) :
    3*q < 2*r := by
  have hb : 24*a*r ≤ 4*b*r := by
    have h := Nat.mul_le_mul_right (4*r) hBad
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have herror' : 24*(q*b) ≤ 24*(a*r)+b*r := by simpa [Nat.mul_assoc] using hError
  have hb' : 24*(a*r) ≤ 4*(b*r) := by simpa [Nat.mul_assoc] using hb
  have hh : 24*(q*b) ≤ 5*(b*r) := by omega
  apply Nat.lt_of_not_ge
  intro h
  have hm := Nat.mul_le_mul_right b h
  have h' : 2*(b*r) ≤ 3*(q*b) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
  have hp : 0 < b*r := Nat.mul_pos hD hr
  omega

theorem honest_separates (q r : Nat) (hr : 0 < r)
    (hError : 23*r ≤ 24*q) : 2*r ≤ 3*q := by omega

-- Every residue receives either floor(M/p) or ceil(M/p) seeds.
theorem per_residue_bound (M p a : Nat)
    (_hp : 0 < p) (ha : a ≤ M/p+1) :
    a*p ≤ M+p := by
  have h := Nat.mul_le_mul_right p ha
  have h2 := Nat.div_mul_le_self M p
  rw [Nat.add_mul] at h
  omega

-- A sum of conditional root-hit probability bounds is enough: no
-- independence of the discrepancy polynomial at different rounds.
theorem union_count (counts : List Nat) (N B : Nat)
    (h : ∀ x ∈ counts, x ≤ B) (hl : counts.length ≤ N) :
    counts.sum ≤ N*B := by
  have haux : counts.sum ≤ counts.length*B := by
    induction counts with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have hxs : ∀ y ∈ xs, y ≤ B := fun y hy => h y (by simp [hy])
      have ht := ih hxs (by simp at hl; omega)
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact Nat.le_trans haux (Nat.mul_le_mul_right _ hl)
#print axioms approximate_separates
#print axioms honest_separates
#print axioms per_residue_bound
#print axioms union_count
end ATG.HighSuccess2898
