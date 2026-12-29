import Std
namespace Z1923

def Agree (S : Nat → Prop) (x y : Nat → Bool) : Prop :=
  ∀ i, S i → x i = y i

/-- A sound forced-coordinate inference extends agreement of any two
    actual witnesses without consuming another advice bit. -/
theorem closure_step (S T : Nat → Prop) (x y : Nat → Bool)
    (old : Agree S x y)
    (forced : ∀ i, T i → x i = y i) :
    Agree (fun i => S i ∨ T i) x y := by
  intro i h
  cases h with
  | inl h => exact old i h
  | inr h => exact forced i h

/-- If the checked closure is complete, two candidates matching the
    seed and all inferred bits are identical as raw Boolean words. -/
theorem complete_agreement (S : Nat → Prop) (alls : ∀ i, S i)
    (x y : Nat → Bool) (h : Agree S x y) : x = y := by
  funext i
  exact h i (alls i)

/-- Binary coordinate advice costs one bit even over an odd prime
    field: modulo any p>=2 actual binary residues are injective. -/
theorem binary_residue_injective (x y p : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hp : 2 ≤ p)
    (h : x % p = y % p) : x = y := by
  have hxp : x < p := by omega
  have hyp : y < p := by omega
  simpa [Nat.mod_eq_of_lt hxp,Nat.mod_eq_of_lt hyp] using h

/-- Naively reducing a divisible congruence can lose a real bit
    constraint; exact prime-power saturation retains it. -/
theorem saturation_trap (x : Nat) (hx : x ≤ 1)
    (h : (2*x) % 4 = 2) : x = 1 := by omega

/-- The actual late witness provides its own sufficient seed advice;
    verification prevents a wrong guess from becoming a false YES. -/
theorem actual_decoder_candidate {W A : Type} (Val : W → Prop)
    (advice : W → A) (dec : A → W)
    (correct : ∀ w, Val w → dec (advice w) = w)
    (w : W) (h : Val w) : ∃ c, Val (dec c) := by
  exact ⟨advice w,by simpa [correct w h] using h⟩

#print axioms closure_step
#print axioms complete_agreement
#print axioms binary_residue_injective
#print axioms saturation_trap
#print axioms actual_decoder_candidate
end Z1923
