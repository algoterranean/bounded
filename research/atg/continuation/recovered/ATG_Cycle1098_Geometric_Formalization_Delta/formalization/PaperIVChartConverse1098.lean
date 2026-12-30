import PaperIVChartInvariant1098
import PaperIVMCVPGeometricSentence1098

namespace ATG.PaperIVChartConverse1098
open ATG.TwoSorted FullFormula ATG.MonotoneTV0
open ATG.PaperIVBalanced1083
open ATG.PaperIVMCVPEmitter1097 ATG.PaperIVChartInvariant1098 ATG.PaperIVMCVPGeometricSentence1098

/-- The sole remaining converse interface is actual layered trace existence
for every valid acyclic descriptor. No arithmetic or gate-semantics
assumptions are needed after this interface. -/
def ChartTraceTotal (M:Model):Prop :=
  ∀ m q,GateWF M m m q→AcyclicRows M m q→∃ Y,ChartTrace M m q Y

theorem trace_total_exact_geometric (M:Model)(HV:Satisfies M V0.Axiom)(h:ChartTraceTotal M):
    ExactAcyclicGeometricTotal M:=by
  intro m q hWF hA
  obtain ⟨Y,hY⟩:=h m q hWF hA
  obtain ⟨W,hW⟩:=chart_witness_of_trace M HV m q hWF hA Y hY
  obtain ⟨I,D,O,hI,hD,hO,_,_,he⟩:=uniform_gate_sparse_reduction M HV m m q hWF
  exact ⟨D,I,O,hI,hD,hO,he.mpr ⟨W,hW⟩⟩

theorem trace_total_literal_geometric (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M)
    (h:ChartTraceTotal M):Holds M n s geometricSentence :=
  (closed_sentence_semantics M n s).mpr (trace_total_exact_geometric M HV h)

#print axioms trace_total_exact_geometric
#print axioms trace_total_literal_geometric
end ATG.PaperIVChartConverse1098
