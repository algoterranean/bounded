import Std

-- If at least three quarters of input rows are good, and each has at
-- least half its coin choices accepted, joint acceptance is at least 3/8.
theorem joint_density (n good coins accepted : Nat)
    (hg : 3*n ≤ 4*good) (ha : good*coins ≤ 2*accepted) :
    3*n*coins ≤ 8*accepted := by
  have h := Nat.mul_le_mul_right coins hg
  calc
    3*n*coins ≤ 4*good*coins := h
    _ = 4*(good*coins) := by rw [Nat.mul_assoc]
    _ ≤ 4*(2*accepted) := Nat.mul_le_mul_left 4 ha
    _ = 8*accepted := by rw [← Nat.mul_assoc]

-- Normalized approximation error strictly below true density forces
-- at least one success under the finite pseudorandom support.
theorem finite_hit (trueCount approxCount err : Nat)
    (hp : err < trueCount) (happrox : trueCount ≤ approxCount+err) :
    0 < approxCount := by omega

theorem verified_selection {α : Type} [DecidableEq α]
    (v : α → Bool) (candidates : List α) (w : α)
    (hw : w ∈ candidates) (hv : v w = true) :
    candidates.any v = true := by
  exact List.any_eq_true.mpr ⟨w,hw,hv⟩

#print axioms joint_density
#print axioms finite_hit
#print axioms verified_selection
