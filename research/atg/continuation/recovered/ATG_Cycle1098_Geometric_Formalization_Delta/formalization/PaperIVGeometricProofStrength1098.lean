import PaperIVGeometricEquivalence1098
import LiteralOpenCompleteness

/-! Turn the arbitrary-model equivalence into actual deductive equivalence
using the repository's checked two-sorted completeness theorem. -/
namespace ATG.PaperIVGeometricProofStrength1098
open ATG.TwoSorted FullFormula ATG.MonotoneTV0 ATG.StandardV0
open ATG.PaperIVGeometricEquivalence1098 ATG.PaperIVMCVPGeometricSentence1098
noncomputable section

def geometricTheory (p:FullFormula):Prop :=
  V0.Axiom p ∨ p=geometricSentence

theorem geometricTheory_models_iff_TV0 (M:Model):
    Satisfies M geometricTheory ↔ Satisfies M TV0Axiom :=by
  constructor
  · intro H
    have HV:Satisfies M V0.Axiom:=fun z hz=>H z (Or.inl hz)
    intro p hp n s
    exact (literal_geometric_implies_TV0 M HV n s (H geometricSentence (Or.inr rfl) n s)) p hp n s
  · intro H
    have HV:Satisfies M V0.Axiom:=fun z hz=>H z (Or.inl hz)
    intro p hp n s
    rcases hp with hv|rfl
    · exact HV p hv n s
    · exact TV0_implies_geometric M HV H n s

theorem geometric_exact_proof_strength (p:FullFormula):
    Provable geometricTheory p ↔ Provable TV0Axiom p:=by
  rw [literal_complete geometricTheory p,literal_complete TV0Axiom p]
  exact ⟨fun h M hM n s=>h M ((geometricTheory_models_iff_TV0 M).mpr hM) n s,
    fun h M hM n s=>h M ((geometricTheory_models_iff_TV0 M).mp hM) n s⟩

theorem TV0_proves_geometric : Provable TV0Axiom geometricSentence :=
  (geometric_exact_proof_strength geometricSentence).mp (.axiomOf (Or.inr rfl))

theorem geometric_proves_MCVP : Provable geometricTheory MCVP :=
  (geometric_exact_proof_strength MCVP).mpr (.axiomOf (Or.inr rfl))

/-- In any extension of V0 (at the level of proof inclusion), the closed
    geometric statement is provable exactly when MCVP is provable. -/
theorem geometric_provable_iff_MCVP_of_V0 (T : Theory)
    (hv : ∀ p, V0.Axiom p → Provable T p) :
    Provable T geometricSentence ↔ Provable T MCVP := by
  constructor
  · intro h
    apply derives_replace _ geometric_proves_MCVP
    intro p hp
    rcases hp with hp|rfl
    · exact hv p hp
    · exact h
  · intro h
    apply derives_replace _ TV0_proves_geometric
    intro p hp
    rcases hp with hp|rfl
    · exact hv p hp
    · exact h

/-- Every standard-sound extension of V0 which fails to contain TV0 in
    deductive strength leaves the exact closed geometric sentence independent. -/
theorem geometric_independent_any_proper_extension (T : Theory)
    (hv : ∀ p, V0.Axiom p → Provable T p)
    (hStd : Satisfies stdCanonical T)
    (hStrict : ¬ (∀ p, Provable TV0Axiom p → Provable T p)) :
    ¬Provable T geometricSentence ∧ ¬Provable T (.not geometricSentence) := by
  constructor
  · intro h
    have hc := (geometric_provable_iff_MCVP_of_V0 T hv).mp h
    apply hStrict
    intro p hp
    apply derives_replace _ hp
    intro q hq
    rcases hq with hq | rfl
    · exact hv q hq
    · exact hc
  · let n₀ : NEnv stdCanonical := fun _ => stdCanonical.zero
    let s₀ : SEnv stdCanonical := fun _ => ⟨[], Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical hStd n₀ s₀ (fun h => h (geometry_standard n₀ s₀))

#print axioms geometric_independent_any_proper_extension
#print axioms geometric_provable_iff_MCVP_of_V0
#print axioms geometric_exact_proof_strength
#print axioms TV0_proves_geometric
#print axioms geometric_proves_MCVP
end
end ATG.PaperIVGeometricProofStrength1098
