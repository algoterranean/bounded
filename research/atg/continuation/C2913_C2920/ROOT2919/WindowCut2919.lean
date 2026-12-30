import Std

namespace ROOT2919
/-- Finite compatibility used for the countably saturated bad-challenge type:
once a challenge defeats the largest cap it defeats every smaller cap. -/
theorem bad_caps_finite {X Z : Type} (R : X → Z → Prop)
    (bounded : Nat → Z → Prop)
    (mono : ∀ {i j z}, i ≤ j → bounded i z → bounded j z)
    (bad : ∀ k, ∃ x, ∀ z, bounded k z → ¬ R x z)
    (ks : List Nat) :
    ∃ x, ∀ k ∈ ks, ∀ z, bounded k z → ¬ R x z := by
  have hmax (ys : List Nat) (k : Nat) (hk : k ∈ ys) : k ≤ ys.foldr max 0 := by
    induction ys with
    | nil => simp at hk
    | cons a as ih =>
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hk) (Nat.le_max_right _ _)
  obtain ⟨x,hx⟩ := bad (ks.foldr max 0)
  exact ⟨x,fun k hk z hz => hx z (mono (hmax ks k hk) hz)⟩

/-- The external saturation step exports a single in-window challenge
for every selected candidate. Every represented record lies under some
standard cap, so no candidate can satisfy the window. -/
theorem omitted_window {I X Z : Type} (valid : I → Prop)
    (challenge : X → Prop) (represented : Z → Prop)
    (Q : I → X → Z → Prop) (cap : Nat → Z → Prop)
    (cofinal : ∀ z, represented z → ∃ k, cap k z)
    (omitted : ∀ i, valid i →
      ∃ x, challenge x ∧ ∀ k z, cap k z → ¬ Q i x z) :
    ¬ ∃ i, valid i ∧ ∀ x, challenge x →
      ∃ z, represented z ∧ Q i x z := by
  intro ⟨i, hi, hwindow⟩
  obtain ⟨x, hx, hbad⟩ := omitted i hi
  obtain ⟨z, hz, hq⟩ := hwindow x hx
  obtain ⟨k, hk⟩ := cofinal z hz
  exact hbad k z hk hq

/-- In the standard finite window the degree may be selected AFTER the
finite maximum elapsed time is known. No uniform degree follows. -/
theorem finite_degree (base elapsed : Nat) (hb : 2 ≤ base) :
    ∃ d : Nat, 0 < d ∧ elapsed ≤ base ^ d := by
  refine ⟨elapsed + 1, Nat.succ_pos _, ?_⟩
  have h : ∀ n : Nat, n ≤ base ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ]
      have hp : 0 < base ^ n := Nat.pow_pos (by omega)
      calc
        n+1 ≤ base^n + base^n := by omega
        _ ≤ base^n * base := by
          rw [← Nat.mul_two]
          exact Nat.mul_le_mul_left _ hb
  exact Nat.le_trans (Nat.le_succ elapsed) (h (elapsed+1))

#print axioms bad_caps_finite
#print axioms omitted_window
#print axioms finite_degree
end ROOT2919
