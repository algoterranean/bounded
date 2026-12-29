import Std
namespace L2342
theorem failure_in_image (W A : Type) (g : W → A) (G : A → W)
    (ok : W → Prop) (h : ∀ w, G (g w) = w ∨ ok w) (w : W)
    (bad : ¬ ok w) : ∃ a, G a = w := by
  exact ⟨g w, (h w).resolve_right bad⟩
theorem failure_card (b fail : Nat) (hf : fail ≤ b) : b*b - b ≤ b*b - fail := by omega
theorem success_half (b fail : Nat) (hb : 2 ≤ b) (hf : fail ≤ b) :
    b*b ≤ 2 * (b*b - fail) := by
  have h : 2*b ≤ b*b := Nat.mul_le_mul_right b hb
  omega
theorem hitting_finder (Seed W : Type) (h : Seed → W)
    (valid : W → Prop) (hit : ∃ s, valid (h s)) : ∃ w, valid w := by
  obtain ⟨s, hs⟩ := hit
  exact ⟨h s, hs⟩
theorem distinct_extra_seed (b fail seeds : Nat) (hf : fail ≤ b) (hs : b < seeds) :
    fail < seeds := Nat.lt_of_le_of_lt hf hs
#print axioms failure_in_image
#print axioms failure_card
#print axioms success_half
#print axioms hitting_finder
#print axioms distinct_extra_seed
end L2342
