import LiteralOpenCompleteness
import PaperIIIInterpreterAnchoredStage

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATG.StandardV0

/-- Full syntactic theorem-set identity follows from the actual Henkin
    completeness proof, not an assumed semantic-to-syntactic principle. -/
theorem actual_theory_equivalence {A B : Theory}
    (h : ∀ M : Model.{0,0},Satisfies M A↔Satisfies M B) (p : FullFormula) :
    Provable A p↔Provable B p := by
  rw [literal_complete A p,literal_complete B p]
  exact ⟨fun ha M hb=>ha M ((h M).mpr hb),fun hb M ha=>hb M ((h M).mp ha)⟩

theorem B1_syntactic_iff_TV0 (p : FullFormula) :
    Provable (interpreterStage 1 1) p ↔ Provable ATG.MonotoneTV0.TV0Axiom p :=
  actual_theory_equivalence B1_models_iff_TV0 p

theorem B_stage_syntactic_iff_fixed_family (p a : Nat) (hp : 0<p) (z : FullFormula) :
    Provable (interpreterStage p a) z↔Provable (interpreterFixedFamily p a) z :=
  actual_theory_equivalence (fun M=>B_stage_models_iff_fixed_family M p a hp) z

theorem anchoredStage_syntactic_iff_upperSource (p a d : Nat) (ha:0<a) (z : FullFormula) :
    Provable (anchoredStage p a d) z↔Provable (upperSource p a d) z :=
  actual_theory_equivalence (fun M=>anchoredStage_models_iff_upperSource M p a d ha) z

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.B1_syntactic_iff_TV0
#print axioms ATGPaperIIIInterpreterSchedule.B_stage_syntactic_iff_fixed_family
#print axioms ATGPaperIIIInterpreterSchedule.anchoredStage_syntactic_iff_upperSource
