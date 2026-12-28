import PaperIVMCVPProperStage1098
import PaperIIIInterpreterProperUnions

namespace ATG.PaperIVMCVPProperUnion1098
open ATG.TwoSorted FullFormula
open ATGPaperIIIInterpreterProperUnions ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterSchedule
open ATG.PaperIVMCVPGeometricSentence1098 ATG.PaperIVMCVPProperStage1098

theorem geometric_independent_proper_union :
    ¬Provable (properUnion interpreterStage) geometricSentence ∧
    ¬Provable (properUnion interpreterStage) (.not geometricSentence) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (proper_union_finite interpreterStage B_stage_proof_mono geometricSentence).mp h
    exact (geometric_independent_all_proper_stages (a:=i+1) (d:=i+2) (by omega) (by omega)).1 hi
  · intro h
    obtain ⟨i,hi⟩ := (proper_union_finite interpreterStage B_stage_proof_mono (.not geometricSentence)).mp h
    exact (geometric_independent_all_proper_stages (a:=i+1) (d:=i+2) (by omega) (by omega)).2 hi

#print axioms geometric_independent_proper_union
end ATG.PaperIVMCVPProperUnion1098
