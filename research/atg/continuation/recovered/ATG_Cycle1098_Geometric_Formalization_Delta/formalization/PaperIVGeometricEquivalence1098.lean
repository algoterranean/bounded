import PaperIVMCVPDNFChart1098
import PaperIVChartConverse1098

namespace ATG.PaperIVGeometricEquivalence1098
open ATG.TwoSorted FullFormula ATG.MonotoneTV0
open ATG.PaperIVMCVPDNFChart1098 ATG.PaperIVChartConverse1098 ATG.PaperIVMCVPGeometricSentence1098

theorem TV0_implies_geometric (M:Model)(HV:Satisfies M V0.Axiom)(HT:Satisfies M TV0Axiom)
    (n:NEnv M)(s:SEnv M):Holds M n s geometricSentence :=
  trace_total_literal_geometric M HV n s
    (fun m q hWF hA=>actual_chart_trace M HV HT m q hWF hA)

/-- Exact literal closed normalized rank-one geometrical totality
characterizes the full MCVP axiom over bare V0, model by model. -/
theorem geometric_iff_TV0 (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M):
    Holds M n s geometricSentence↔Satisfies M TV0Axiom :=
  ⟨literal_geometric_implies_TV0 M HV n s,fun HT=>TV0_implies_geometric M HV HT n s⟩

#print axioms TV0_implies_geometric
#print axioms geometric_iff_TV0
end ATG.PaperIVGeometricEquivalence1098
