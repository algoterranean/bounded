import Std
namespace FiniteWitness2995

-- In the standard universe, a unique certified word fixes each bit.
-- In a witness-omitting hull, both bit answers satisfy the universal
-- condition. This is not an open-graph verifier.
def GoodBit {W I : Type} (valid : W → Prop) (bit : W → I → Bool)
    (i : I) (b : Bool) : Prop := ∀ w, valid w → bit w i = b

theorem unique_bit {W I : Type} (valid : W → Prop) (bit : W → I → Bool)
    (w : W) (hw : valid w)
    (unique : ∀ z, valid z → z = w) (i : I) (b : Bool) :
    GoodBit valid bit i b ↔ bit w i = b := by
  constructor
  · intro h; exact h w hw
  · intro h z hz; rw [unique z hz]; exact h

theorem vacuous_bits {W I : Type} (valid : W → Prop) (bit : W → I → Bool)
    (om : ¬∃ w, valid w) : ∀ i b, GoodBit valid bit i b := by
  intro i b w hw
  exact False.elim (om ⟨w,hw⟩)

theorem reconstruct {W I : Type} (valid : W → Prop) (bit : W → I → Bool)
    (ext : ∀ a b : W, (∀ i, bit a i = bit b i) → a=b)
    (w out : W) (hw : valid w)
    (h : ∀ i, GoodBit valid bit i (bit out i)) :
    valid out := by
  have he := ext w out (fun i => h i w hw)
  exact he ▸ hw

-- Logical finite-fragment witnessing kernel: for the same sample
-- point, if all finite proof constraints hold, some output checks.
-- The statistical union bound and compactness are external.
theorem finite_good_implies_success {Ω W : Type}
    (good : Ω → Prop) (candidates : Ω → List W) (V : W → Prop)
    (entails : ∀ ω, good ω → ¬∀ w ∈ candidates ω, ¬V w)
    (ω : Ω) (hg : good ω) : ∃ w ∈ candidates ω, V w := by
  classical
  by_cases h : ∃ w ∈ candidates ω, V w
  · exact h
  · exact False.elim (entails ω hg (fun w hm hw => h ⟨w,hm,hw⟩))

#print axioms unique_bit
#print axioms vacuous_bits
#print axioms reconstruct
#print axioms finite_good_implies_success
end FiniteWitness2995
