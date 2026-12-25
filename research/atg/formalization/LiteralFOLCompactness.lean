import LiteralFOLEntailment

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open FirstOrder FirstOrder.Language
open scoped FirstOrder
noncomputable section

theorem finite_source_support (T : ATG.TwoSorted.FullFormula.Theory) (L : List lang.Sentence)
    (hL : ∀ z∈L,z∈translateTheory T) :
    ∃ W : List FullFormula, (∀ w∈W,T w) ∧
      ∀ z∈L,z∈translateTheory (fun p=>p∈W) := by
  induction L with
  | nil=>exact ⟨[],by simp,by simp⟩
  | cons z L ih=>
    obtain ⟨W,hW,hr⟩:=ih (fun y hy=>hL y (List.mem_cons_of_mem _ hy))
    rcases hL z (by simp) with h|⟨p,hp,rfl⟩
    · refine ⟨W,hW,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Or.inl h
      · exact hr y hy
    · refine ⟨p::W,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact hp
        · exact hW w hw
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Or.inr ⟨p,by simp,rfl⟩
        · rcases hr y hy with h|⟨w,hw,rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨w,List.mem_cons_of_mem _ hw,rfl⟩

/-- Actual semantic compactness for the literal closed two-sorted source
    language, imported through the checked sort encoding from Mathlib's
    FOL compactness theorem. Not an assumed completeness theorem. -/
theorem literal_semantic_finite_support (T : ATG.TwoSorted.FullFormula.Theory)
    (hclosed : ∀ p,T p→fullScoped 0 0 p) (p : FullFormula)
    (h : semanticClosed T p) :
    ∃ W : List FullFormula,(∀ w∈W,T w) ∧ semanticClosed (fun z=>z∈W) p := by
  classical
  have hf := (literal_semantic_iff_mathlib T hclosed p h.1).mp h
  obtain ⟨F,hFT,hF⟩ := FirstOrder.Language.Theory.models_iff_finset_models.mp hf
  obtain ⟨W,hW,hr⟩:=finite_source_support T F.toList
    (fun z hz=>hFT (Finset.mem_toList.mp hz))
  refine ⟨W,hW,(literal_semantic_iff_mathlib _ (fun z hz=>hclosed z (hW z hz)) p h.1).mpr ?_⟩
  apply FirstOrder.Language.Theory.models_of_models_theory ?_ hF
  intro z hz
  exact FirstOrder.Language.Theory.models_sentence_of_mem
    (hr z (Finset.mem_toList.mpr hz))

#print axioms finite_source_support
#print axioms literal_semantic_finite_support
end
end ATG.LiteralFOL
