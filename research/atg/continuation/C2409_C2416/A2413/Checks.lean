import Std
namespace A2413
-- If a chart really represents internal existential truth, a false terminal
-- and true initial entry produce the PIND witness edge.
theorem chartBoundary {I : Type} (succ : I → I) (P : I → Prop) (b : I → Bool)
    (correct : ∀ i, P i ↔ b i = true)
    (i : I) (old : b i = true) (new : b (succ i) = false) :
    P i ∧ ¬ P (succ i) := by
  constructor
  · exact (correct i).mpr old
  · intro h
    have := (correct (succ i)).mp h
    simp [new] at this
-- Self-reduction decision invariants only need existence locally.
theorem branchPositive {W : Type} (P : W → Prop) (bit : W → Bool)
    (h : ∃ w, P w) : (∃ w, P w ∧ bit w = false) ∨ (∃ w, P w ∧ bit w = true) := by
  obtain ⟨w,hw⟩ := h
  cases hb : bit w
  · exact Or.inl ⟨w,hw,hb⟩
  · exact Or.inr ⟨w,hw,hb⟩
-- A paid uniform selector yields collection pointwise; sequence assembly is
-- an additional explicit input interface (the FP compiler).
theorem collectViaChart {I W S : Type} (R : I → W → Prop)
    (select : I → W) (pack : S) (read : S → I → W)
    (valid : ∀ i, R i (select i)) (packing : ∀ i, read pack i = select i) :
    ∃ s, ∀ i, R i (read s i) := by
  exact ⟨pack,fun i => by rw [packing i]; exact valid i⟩
#print axioms chartBoundary
#print axioms branchPositive
#print axioms collectViaChart
end A2413
