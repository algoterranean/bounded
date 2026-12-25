import LiteralFOLTagAxioms
import TV0MixedSemanticOrder
import Mathlib.ModelTheory.Satisfiability

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder
noncomputable section

def translateTheory (T : ATG.TwoSorted.FullFormula.Theory) : lang.Theory :=
  tagAxioms ∪ {z | ∃ p,T p ∧ z=translateSentence p}

/-- An actual sorted structure satisfying the closed literal source axioms,
    with a supplied string witness, induces an ordinary FOL model of the
    translated theory with concrete tag axioms. -/
theorem source_model_translates (T : ATG.TwoSorted.FullFormula.Theory)
    (hclosed : ∀ p,T p→fullScoped 0 0 p)
    (M : ATG.TwoSorted.Model.{0,0}) (hM : Satisfies M T)
    (ne : NEnv M) (se : SEnv M) :
    letI := sumStructure M; Carrier M ⊨ translateTheory T := by
  letI := sumStructure M
  apply (FirstOrder.Language.Theory.model_iff _).mpr
  intro z hz
  rcases hz with hz|⟨p,hp,rfl⟩
  · exact (tagAxioms_models_iff (Carrier M)).mpr (sum_tagClosed M (se 0)) _ hz
  · exact (sentence_realize (sumInterp M) p (hclosed p hp) ne se).mpr (hM p hp ne se)

/-- An arbitrary conventional FOL model of the tagged translated theory
    decodes to the actual two-sort model of the source, not just a
    syntactic interpretation. -/
theorem translated_model_recovers (T : ATG.TwoSorted.FullFormula.Theory)
    (hclosed : ∀ p,T p→fullScoped 0 0 p)
    (V : Type) [lang.Structure V] [V ⊨ translateTheory T] :
    ∃ C : TagClosed V,Satisfies (modelOfFO V C) T := by
  have C : TagClosed V := (tagAxioms_models_iff V).mp
    (fun z hz=>FirstOrder.Language.Theory.realize_sentence_of_mem (translateTheory T) (Or.inl hz))
  refine ⟨C,?_⟩
  intro p hp ne se
  exact (sentence_realize (interpOfFO V C) p (hclosed p hp) ne se).mp
    (FirstOrder.Language.Theory.realize_sentence_of_mem (translateTheory T) (Or.inr ⟨p,hp,rfl⟩))

/-- Exact semantic entailment equivalence for every closed literal theory
    and every closed literal sentence, via the ordinary Mathlib FO
    language. This is a genuine sort encoding plus decoding, not an
    unproved assertion of a translation's correctness. The custom
    syntactic completeness theorem is deliberately a separate question. -/
theorem literal_semantic_iff_mathlib (T : ATG.TwoSorted.FullFormula.Theory)
    (hclosed : ∀ p,T p→fullScoped 0 0 p) (p : FullFormula) (hp : fullScoped 0 0 p) :
    semanticClosed T p ↔ translateTheory T ⊨ᵇ translateSentence p := by
  rw [FirstOrder.Language.Theory.models_sentence_iff]
  constructor
  · rintro ⟨_,hsem⟩ V
    obtain ⟨C,hM⟩ := translated_model_recovers T hclosed V
    obtain ⟨s,hs⟩ := C.strExists
    let M := modelOfFO V C
    let ne : NEnv M := fun _=>M.zero
    let se : SEnv M := fun _=>⟨s,hs⟩
    exact (sentence_realize (interpOfFO V C) p hp ne se).mpr (hsem M hM ne se)
  · intro h
    refine ⟨hp,?_⟩
    intro M hM ne se
    letI := sumStructure M
    letI : Carrier M ⊨ translateTheory T := source_model_translates T hclosed M hM ne se
    letI : Nonempty (Carrier M) := ⟨Sum.inl M.zero⟩
    exact (sentence_realize (sumInterp M) p hp ne se).mp
      (h (FirstOrder.Language.Theory.ModelType.of (translateTheory T) (Carrier M)))

#print axioms source_model_translates
#print axioms translated_model_recovers
#print axioms literal_semantic_iff_mathlib
end
end ATG.LiteralFOL
