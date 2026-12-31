import Std.Tactic
namespace Isolation3406

-- Integer numerator inequality for two event counts: ≥1 and ≥2.
theorem uniqueCountPositive {total one many sampleTotal sampleOne sampleMany : Nat}
    (hm : many ≤ one) (hs : sampleMany ≤ sampleOne)
    (hgap : 8 * (one-many) ≥ total) (ht : 0 < total)
    (hsm : 0 < sampleTotal)
    (hupper : sampleMany * total * 32 ≤ many * sampleTotal * 32 + total * sampleTotal)
    (hlower : one * sampleTotal * 32 ≤ sampleOne * total * 32 + total * sampleTotal) :
    sampleMany < sampleOne := by
  by_cases h : sampleMany < sampleOne
  · exact h
  · exfalso
    have he : sampleMany = sampleOne := by omega
    have hg : total ≤ 8 * (one - many) := hgap
    have h₁ := Nat.mul_le_mul_right (4 * sampleTotal) hg
    have h₂ : 0 < total * sampleTotal := Nat.mul_pos ht hsm
    have h₃ : one = many + (one-many) := by omega
    rw [he] at hupper
    rw [h₃] at hlower
    simp only [Nat.add_mul] at hlower
    -- reorder integer products, then use the scaled gap.
    have h₄ : 32 * ((one-many)*sampleTotal) ≤ 2*(total*sampleTotal) := by
      have hu : sampleOne * total * 32 ≤ many * sampleTotal * 32 + total * sampleTotal := hupper
      omega
    have h₅ : 4*(total*sampleTotal) ≤ 32*((one-many)*sampleTotal) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h₁
    omega

-- Choosing one from a singleton fiber yields consistent independent bits.
theorem bitUnique {α : Type} (V : α → Prop) (bit : α → Nat → Bool)
    (x : α) (hx : V x) (hu : ∀ y, V y → y=x) (i : Nat) :
    (∃ y, V y ∧ bit y i = true) ↔ bit x i = true := by
  constructor
  · rintro ⟨y, hy, hb⟩
    rwa [hu y hy] at hb
  · intro hb
    exact ⟨x,hx,hb⟩

theorem countMoment {z : Nat} : z ≤ (if z=1 then 1 else 0) + z*(z-1) := by
  by_cases h:z=1
  · simp [h]
  · simp only [h, if_false, Nat.zero_add]
    by_cases hz:z=0
    · simp [hz]
    · have hh:1≤z-1 := by omega
      simpa using (Nat.mul_le_mul_left z hh)

#print axioms uniqueCountPositive
#print axioms bitUnique
#print axioms countMoment
end Isolation3406
