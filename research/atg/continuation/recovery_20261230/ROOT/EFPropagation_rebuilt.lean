import Std
namespace EFPropagation
theorem additive_bound (length : Nat → Nat) (budget : Nat) (steps : Nat)
    (step : ∀ j < steps, length (j + 1) ≤ length j + budget) :
    ∀ j ≤ steps, length j ≤ length 0 + j * budget := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have hj : j < steps := by omega
    have hb := ih (Nat.le_of_lt hj)
    have hs := step j hj
    rw [Nat.succ_mul]
    omega
theorem paid_history_bound (length : Nat → Nat) (overhead steps cap : Nat)
    (step : ∀ j < steps, length (j + 1) ≤ length j + overhead)
    (paid : length 0 + steps * overhead ≤ cap) :
    ∀ j ≤ steps, length j ≤ cap := by
  intro j hj
  have h := additive_bound length overhead steps step j hj
  have hm := Nat.mul_le_mul_right overhead hj
  omega
theorem propagate_with_cap {X P : Type} (b : Nat → X) (p : Nat → P)
    (E : X → P → Prop) (len : P → Nat) (steps cap : Nat)
    (h0 : E (b 0) (p 0))
    (hcap : ∀ j ≤ steps, len (p j) ≤ cap)
    (hstep : ∀ j < steps, E (b j) (p j) → len (p j) ≤ cap →
      E (b (j + 1)) (p (j + 1))) :
    ∀ j ≤ steps, E (b j) (p j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro h
    have hj : j < steps := by omega
    exact hstep j hj (ih (Nat.le_of_lt hj)) (hcap j (Nat.le_of_lt hj))
theorem contradiction_of_paid_propagation {X P W : Type} (b : Nat → X)
    (p : Nat → P) (E : X → P → Prop) (R : X → W → Prop)
    (len : P → Nat) (steps cap : Nat) (zero : X) (w : W)
    (hend : b steps = zero) (hw : R zero w)
    (sound : ∀ x q u, E x q → ¬ R x u)
    (h0 : E (b 0) (p 0))
    (hcap : ∀ j ≤ steps, len (p j) ≤ cap)
    (hstep : ∀ j < steps, E (b j) (p j) → len (p j) ≤ cap →
      E (b (j + 1)) (p (j + 1))) : False := by
  have he := propagate_with_cap b p E len steps cap h0 hcap hstep steps (Nat.le_refl _)
  rw [hend] at he
  exact sound zero (p steps) w he hw
#print axioms additive_bound
#print axioms paid_history_bound
#print axioms propagate_with_cap
#print axioms contradiction_of_paid_propagation
end EFPropagation
