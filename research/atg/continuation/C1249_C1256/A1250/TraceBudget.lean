import Std
namespace A1250

theorem actual_budget_full (ell traceSize : Nat) (h : 2^ell ≤ traceSize) :
    min (2^ell) traceSize = 2^ell := Nat.min_eq_left h

theorem literal_clock_floor (d n : Nat) : 2^d ≤ (n+2)^d := by
  exact Nat.pow_le_pow_left (by omega) _

theorem separate_input_clock (d n a k : Nat) (hle : k+a ≤ d) :
    2^k * (n+2)^a ≤ (n+2)^d := by
  calc
    2^k * (n+2)^a ≤ (n+2)^k * (n+2)^a :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^(k+a) := (Nat.pow_add _ _ _).symm
    _ ≤ (n+2)^d := Nat.pow_le_pow_right (by omega) hle

theorem cap_exact (M ell : Nat) (hM : 0 < M) : (M*ell)/M = ell := by
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel _ hM

theorem genuine_repeat_failure {W : Type} (V : W → Prop) (terminalNo : Prop)
    (w : W) (hv : V w) : ¬ (terminalNo ∧ ¬ V w) := fun h => h.2 hv

theorem positive_to_inverse {W X Y : Type} (V : Y → W → Prop) (project : W → X)
    (f : X → Y) (h : ∀ y w, V y w → f (project w) = y)
    (y : Y) (w : W) (hv : V y w) : f (project w) = y := h y w hv

#print axioms actual_budget_full
#print axioms literal_clock_floor
#print axioms separate_input_clock
#print axioms cap_exact
#print axioms genuine_repeat_failure
#print axioms positive_to_inverse
end A1250
