import Std
namespace R2329

-- Exact increment-work recurrence: even words cost two, nonterminal odd
-- words add two to the corresponding shorter increment.
def incWork : Nat → Nat
  | 0 => 0
  | n+1 => incWork n + 4*(2^n) - 2

theorem inc_closed (n : Nat) : incWork n + 2*n + 4 = 4*(2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [incWork, Nat.pow_succ]
    have h : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
    omega

def elapsed (n : Nat) := (2*n+3) + incWork n + (n+1)

theorem elapsed_closed (n : Nat) : elapsed n = 4*(2^n)+n := by
  have h := inc_closed n
  unfold elapsed
  omega

theorem pow_lower (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have h : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
    omega

theorem enough_time (n : Nat) : 2^n ≤ elapsed n := by
  rw [elapsed_closed]; omega

theorem capped_clock (n : Nat) : elapsed n ≤ 2^(2*n+4) := by
  rw [elapsed_closed]
  have h := pow_lower n
  have hm : n ≤ 2*n+4 := by omega
  have h4 : n+4 ≤ 2*n+4 := by omega
  have hp : 2^(n+4) ≤ 2^(2*n+4) := Nat.pow_le_pow_right (by decide) h4
  have he : 2^(n+4) = 16*2^n := by
    rw [Nat.pow_add]
    omega
  omega

-- A fixed equality/if proof pattern applicable to ordinary PV terms.
def guard {W : Type} (valid : W → Bool) (w dummy : W) :=
  if valid w then (true,w) else (false,dummy)

theorem guard_sound {W : Type} (valid : W → Bool) (w dummy : W)
    (success : (guard valid w dummy).1 = true) :
    valid (guard valid w dummy).2 = true := by
  cases h : valid w <;> simp [guard,h] at *

-- Uniform successful compact forecasting would be an actual decision procedure
-- by checking returned witnesses. This is the logical bridge; time bounds external.
theorem forecast_decides {F W : Type} (Val : F → W → Prop) (G : F → List W)
    (covers : ∀ f, (∃ w,Val f w) → ∃ w,w ∈ G f ∧ Val f w)
    (f : F) : (∃ w,w ∈ G f ∧ Val f w) ↔ ∃ w,Val f w := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩ := h
    exact ⟨w,hw⟩
  · exact covers f

theorem same_no_upgrade (Val : Prop) (hv : Val) : ¬ (¬ Val) := fun h => h hv

theorem packet_length_budget (trace : Nat) (h : 2 ≤ trace) :
   trace ≤ 2*trace+6 := by omega

#print axioms inc_closed
#print axioms elapsed_closed
#print axioms pow_lower
#print axioms enough_time
#print axioms capped_clock
#print axioms guard_sound
#print axioms forecast_decides
#print axioms same_no_upgrade
#print axioms packet_length_budget
end R2329
