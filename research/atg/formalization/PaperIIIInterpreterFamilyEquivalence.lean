import PaperIIIInterpreterFixedFamily
import PaperIIINativeFixedFamilyReverse

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native ATGPaperIIIInterpreterGrant ATGPaperIIINativeFixedFamilyReverse
open ATG.GuardedResourcePrograms

theorem fixed_family_entails_B_stage (M : Model) (p a : Nat) (hp:0<p)
    (H : Satisfies M (interpreterFixedFamily p a)) : Satisfies M (interpreterStage p a) := by
  have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
  have hAll : ∀ E C,parseMarked .search E=some C→
      ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p a E C) :=
    fun E C hp=>H _ (Or.inr ⟨E,C,hp,rfl⟩)
  intro z hz n s
  rcases hz with hv|rfl
  · exact HV z hv n s
  · exact fixed_family_implies_B M HV p a hp hAll n s

/-- One genuine interpreter stage and the entire literal separately fixed
    legal search-machine prefix family have identical actual model classes
    at every positive rational guard, even for arbitrarily large raw host. -/
theorem B_stage_models_iff_fixed_family (M : Model) (p a : Nat) (hp:0<p) :
    Satisfies M (interpreterStage p a) ↔ Satisfies M (interpreterFixedFamily p a) :=
  ⟨B_stage_entails_fixed_family M p a hp,fixed_family_entails_B_stage M p a hp⟩

#print axioms fixed_family_entails_B_stage
#print axioms B_stage_models_iff_fixed_family
end ATGPaperIIIInterpreterSchedule
