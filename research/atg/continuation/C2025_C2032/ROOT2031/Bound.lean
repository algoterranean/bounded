import Std
namespace Root2031
theorem clipped_timeout (b top τ : Nat)
  (hτ : τ ≤ top) (ht : min b top < τ) : b < τ ∧ b < top := by omega

theorem cofinal_stage {W : Type} (len : W → Nat) (carrier : Nat → Nat)
  (hbound : ∀ w, ∃ s, len w ≤ carrier s)
  (hstep : ∀ s, ∃ t, carrier s < t) :
  ∀ w, ∃ t, len w < t := by
  intro w
  obtain ⟨s, hs⟩ := hbound w
  obtain ⟨t, ht⟩ := hstep s
  exact ⟨t, Nat.lt_of_le_of_lt hs ht⟩

theorem no_uniform_elapsed (elapsed : Nat → Nat) (cap : Nat)
    (large : ∃ q, cap < elapsed q) : ¬ ∀ q, elapsed q ≤ cap := by
  intro small
  obtain ⟨q, hq⟩ := large
  exact Nat.not_lt_of_ge (small q) hq

theorem exponent_excluded (τ ceiling bound : Nat)
  (ht : ceiling < τ) (hc : bound ≤ ceiling) : ¬ τ ≤ bound := by omega

theorem timed_record_too_large {W : Type} (mem : W → Prop) (len : W → Nat)
  (τ cap : Nat) (bound : ∀ w, mem w → len w ≤ cap) (h : cap < τ)
  (w : W) (paid : τ ≤ len w) : ¬ mem w := by
  intro hw
  have hb := bound w hw
  omega

#print axioms clipped_timeout
#print axioms cofinal_stage
#print axioms no_uniform_elapsed
#print axioms exponent_excluded
#print axioms timed_record_too_large
end Root2031
