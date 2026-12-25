import LiteralContextComplete
import LiteralFOLEntailment

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-- The actual custom finite derivation calculus agrees exactly with
    conventional Mathlib FOL semantic entailment on the checked tagged
    encoding of every closed theory and sentence. -/
theorem literal_provable_iff_mathlib_closed (T : ATG.TwoSorted.FullFormula.Theory)
    (hT : ∀ q,T q→fullScoped 0 0 q) (p : FullFormula) (hp : fullScoped 0 0 p) :
    Provable T p ↔ translateTheory T ⊨ᵇ translateSentence p := by
  rw [←literal_semantic_iff_mathlib T hT p hp,
    literal_semanticClosed_eq_syntacticClosed_all T]
  exact ⟨fun h=>⟨hp,h⟩,And.right⟩

/-- Arbitrary open literal axioms are interpreted universally, and their
    actual universal closures can be inserted and removed in the custom
    proof system. This is an exact bridge for every original formula. -/
theorem literal_provable_iff_mathlib (T : ATG.TwoSorted.FullFormula.Theory) (p : FullFormula) :
    Provable T p ↔ translateTheory (closeTheory T) ⊨ᵇ translateSentence (universalClose p) := by
  rw [←literal_provable_iff_mathlib_closed _ (closeTheory_closed T) _ (universalClose_closed p)]
  constructor
  · intro h
    exact derives_closeN (derives_closeS ((closeTheory_provable T p).mp h) _) _
  · intro h
    apply (closeTheory_provable T p).mpr
    exact derives_closeS_body (closeTheory_closed T) p _
      (derives_closeN_body (closeTheory_closed T) _ _ h)

/-- Local contexts remain local, by a single implication from the explicit
    conjunction, rather than incorrectly universalizing assumptions. -/
theorem literal_context_iff_mathlib (T : ATG.TwoSorted.FullFormula.Theory)
    (Γ : List FullFormula) (p : FullFormula) :
    Derives T Γ p ↔ translateTheory (closeTheory T) ⊨ᵇ
      translateSentence (universalClose (.implies (conjunction Γ) p)) :=
  (context_deduction Γ p).trans (literal_provable_iff_mathlib T _)

end ATG.LiteralFOL
#print axioms ATG.LiteralFOL.literal_provable_iff_mathlib_closed
#print axioms ATG.LiteralFOL.literal_provable_iff_mathlib
#print axioms ATG.LiteralFOL.literal_context_iff_mathlib
