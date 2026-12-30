import PaperIVMCVPGeometricSentence1098

/-! Exact unconditional independence criterion for the *closed* literal
source-tagged geometric totality sentence, using the actual calculus's
soundness. Theory-specific strict-stage countermodels can now be plugged in. -/
namespace ATG.PaperIVMCVPGeometricIndependence1098
open ATG.TwoSorted FullFormula ATG.MonotoneTV0 ATG.StandardV0
open ATG.PaperIVMCVPGeometricSentence1098
noncomputable section

theorem geometric_independent_of (T:Theory)(hStd:Satisfies stdCanonical T)
    (M:Model)(HV:Satisfies M V0.Axiom)(hM:Satisfies M T)(hNot:¬Satisfies M TV0Axiom):
    ¬Provable T geometricSentence ∧ ¬Provable T (.not geometricSentence) :=by
  classical
  have hFail:∃ n:NEnv M,∃ s:SEnv M,¬Holds M n s MCVP:=by
    by_contra! h
    apply hNot
    intro p hp n s
    rcases hp with hv|rfl
    · exact HV p hv n s
    · exact h n s
  obtain ⟨n,s,_⟩:=hFail
  constructor
  · exact countermodel_nonproof M hM n s (literal_geometric_omission M HV hNot n s)
  · let n₀:NEnv stdCanonical:=fun _=>stdCanonical.zero
    let s₀:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical hStd n₀ s₀ (fun h=>h (geometry_standard n₀ s₀))

#print axioms geometric_independent_of
end
end ATG.PaperIVMCVPGeometricIndependence1098
