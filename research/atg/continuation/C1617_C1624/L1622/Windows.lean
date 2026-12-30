import Std

theorem interval_subwindow (b a hi top : Nat) (hba : b ≤ a)
    (hht : hi ≤ top) :
    ∀ x, a ≤ x → x ≤ hi → b ≤ x ∧ x ≤ top :=
  fun _ hax hxh => ⟨Nat.le_trans hba hax, Nat.le_trans hxh hht⟩

theorem all_stage_exponent (q k r : Nat)
    (h : 2*q ≤ (k+2)^2) :
    (2*q)*(k+2)^(r+1) ≤ (k+2)^(r+3) := by
  have h' := Nat.mul_le_mul_right ((k+2)^(r+1)) h
  calc
    _ ≤ (k+2)^2 * (k+2)^(r+1) := h'
    _ = (k+2)^(2+(r+1)) := (Nat.pow_add _ _ _).symm
    _ = (k+2)^(r+3) := by congr 1 <;> omega

theorem accepted_seed_hit (realMass prgMass error : Int)
    (h : realMass > error) (close : realMass - error ≤ prgMass) :
    0 < prgMass := by omega

#print axioms interval_subwindow
#print axioms all_stage_exponent
#print axioms accepted_seed_hit
