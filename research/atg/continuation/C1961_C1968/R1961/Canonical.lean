import Std
namespace R1961

theorem normalizationMin {W : Type} (val : W → Prop) (le : W → W → Prop)
    (norm : W → W) (_preserve : ∀ w, val w → val (norm w))
    (decrease : ∀ w, val w → le (norm w) w)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (w : W) (hw : val w) (minImage : ∀ z, val z → le w (norm z)) :
    val w ∧ ∀ z, val z → le w z := by
  exact ⟨hw,fun z hz => trans w (norm z) z (minImage z hz) (decrease z hz)⟩

theorem imageImproves {W : Type} (less : W → W → Prop) (norm : W → W)
    (monoDown : ∀ z w, less z w → less (norm z) w)
    (w z : W) (h : less z w) : less (norm z) w := monoDown z w h

theorem noSmaller {W : Type} (val : W → Prop) (less : W → W → Prop)
    (norm : W → W) (preserve : ∀ z, val z → val (norm z))
    (monoDown : ∀ z w, less z w → less (norm z) w)
    (w : W) (hw : val w)
    (noNormalized : ∀ z, val (norm z) → ¬less (norm z) w) :
    val w ∧ ∀ z, val z → ¬less z w := by
  refine ⟨hw,?_⟩
  intro z hz hl
  exact noNormalized z (preserve z hz) (monoDown z w hl)

theorem finalTokenSafe {W C : Type} (val : W → Prop) (less : W → W → Prop)
    (lessWitness : W → C → Prop)
    (proj : ∀ w c, lessWitness w c → ∃ z, val z ∧ less z w)
    (w : W) (min : ∀ z, val z → ¬less z w) : ∀ c, ¬lessWitness w c := by
  intro c hc
  obtain ⟨z,hz,hl⟩ := proj w c hc
  exact min z hz hl

theorem finalStateFactor {W O State R : Type} (build : W → O → State)
    (out : State → R) (hidden : R)
    (noGuess : ∀ w o, out (build w o) ≠ hidden) :
    ¬∃ w o, out (build w o) = hidden := by
  intro h
  obtain ⟨w,o,hwo⟩ := h
  exact noGuess w o hwo

#print axioms normalizationMin
#print axioms imageImproves
#print axioms noSmaller
#print axioms finalTokenSafe
#print axioms finalStateFactor
end R1961
