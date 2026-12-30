import Std
namespace TwoRound3055
variable {P Q : Type}
theorem pass_iff_second
    (first : P → Prop) (second : P → Q → Prop) (fixed : P → Q → Prop)
    (p0 : P) (h0 : first p0)
    (stable : ∀ p, first p → ∀ q, second p q ↔ fixed p0 q) :
    (∃ p q, first p ∧ second p q) ↔ ∃ q, fixed p0 q := by
  constructor
  · rintro ⟨p,q,hp,hq⟩
    exact ⟨q,(stable p hp q).mp hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨p0,q,h0,(stable p0 h0 q).mpr hq⟩

theorem second_yes_iff
    {F W R : Type} (formula : F) (val : F → W → Prop) (pass : R → Prop)
    (projection : R → W)
    (lift : ∀ w, val formula w → ∃ r, pass r)
    (sound : ∀ r, pass r → val formula (projection r)) :
    (∃ r, pass r) ↔ ∃ w, val formula w := by
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨projection r,sound r hr⟩
  · rintro ⟨w,hw⟩
    exact lift w hw

theorem monotone_pow_bound (a b c d : Nat) (h : a ≤ b) :
    a ^ (c*d) ≤ b ^ (c*d) := Nat.pow_le_pow_left h _

theorem twice_power (a d : Nat) :
    (a^d)^d = a^(d*d) := by rw [Nat.pow_mul]

#print axioms pass_iff_second
#print axioms second_yes_iff
#print axioms monotone_pow_bound
#print axioms twice_power
end TwoRound3055
