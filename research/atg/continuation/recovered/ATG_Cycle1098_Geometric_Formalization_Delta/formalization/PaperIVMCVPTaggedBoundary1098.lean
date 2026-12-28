import PaperIVMCVPStandardGate1098
import PaperIVMCVPRankOmission1097

/-! Exact source-tagged sparse rank family, in the original single-chart
compiler (not arbitrary sparse matrices). Standard truth and model omission
are stated using the actual GateWord and EmittedWord predicates. -/
namespace ATG.PaperIVMCVPTaggedBoundary1098
open ATG.TwoSorted FullFormula ATG.StandardV0 ATG.MonotoneTV0
open ATGPaperIIIV0Arith
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1081 ATG.PaperIVBalanced1082 ATG.PaperIVBalanced1083
open ATG.PaperIVMCVPEmitter1097 ATG.PaperIVMCVPRankOmission1097 ATG.PaperIVMCVPStandardGate1098

def TaggedRankTarget (M:Model)(m:M.Num)(q:SEnv M)(I:M.Str)(rp:M.Num)(O:M.Str):Prop :=
    GateWord M m m q I ∧ suc M rp=rectAreaM M m m ∧
    EmittedWord M m m I O ∧
    Eval M (numEnv rp (outRowsM M m m)) (strEnv O O) sparseInput

def TaggedRankTotal (M:Model):Prop :=
    ∀ m q,GateWF M m m q→AcyclicRows M m q→
      ∃ I rp O,TaggedRankTarget M m q I rp O ∧
        Holds M (numEnv rp (outRowsM M m m)) (fun _=>O) sparseRankOnly

def TaggedRankOmission (M:Model):Prop :=
    ∃ m q I rp O,GateWF M m m q∧AcyclicRows M m q∧TaggedRankTarget M m q I rp O ∧
      ¬Holds M (numEnv rp (outRowsM M m m)) (fun _=>O) sparseRankOnly

theorem standard_tagged_rank_total : TaggedRankTotal stdCanonical :=by
  intro m q hWF hac
  obtain ⟨W,hW⟩:=standard_gate_witness m q hWF hac
  obtain ⟨I,rp,O,hGate,hDim,hEmit,_,hSparse,hiff⟩:=
    uniform_gate_sparse_reduction stdCanonical std_satisfies_V0 m m q hWF
  exact ⟨I,rp,O,⟨hGate,hDim,hEmit,hSparse⟩,hiff.mpr ⟨W,hW⟩⟩

theorem tagged_rank_omission (M:Model)(HV:Satisfies M V0.Axiom)
    (hNot:¬Satisfies M TV0Axiom):TaggedRankOmission M:=by
  obtain ⟨m,q,D,k,O,hWF,hAcyc,hInp,hiff,hNotW⟩:=model_omits_rank_witness M HV hNot
  have hNo:¬∃ W,GateWitness M m m q W:=fun hW=>hNotW (hiff.mpr hW)
  obtain ⟨I,rp,O',hGate,hDim,hEmit,_,hSparse,hiff'⟩:=
    uniform_gate_sparse_reduction M HV m m q hWF
  exact ⟨m,q,I,rp,O',hWF,hAcyc,⟨hGate,hDim,hEmit,hSparse⟩,fun hRank=>hNo (hiff'.mp hRank)⟩

theorem tagged_rank_total_iff_gate_total (M:Model)(HV:Satisfies M V0.Axiom):
    TaggedRankTotal M ↔
      ∀ m q,GateWF M m m q→AcyclicRows M m q→∃ W,GateWitness M m m q W:=by
  constructor
  · intro h m q hWF hac
    obtain ⟨I,rp,O,⟨hGate,hDim,hEmit,hSparse⟩,hW⟩:=h m q hWF hac
    have hLegal:Eval M (numEnv m m) (strEnv I I) inputWellFormed :=
      (gate_legal M HV q m m I hGate hWF).1
    have hWidth:Eval M (numEnv m m) (strEnv I I) rowWidth :=
      (gate_legal M HV q m m I hGate hWF).2
    have hiff:=emitted_sparseRankOnly_iff M HV m m rp I O hDim hEmit hLegal hWidth
    -- Exact emitted rank iff vector theorem and exact gate-vector semantics.
    exact (gate_vector_iff M HV q m m I hGate hWF).mp (hiff.mp hW)
  · intro h m q hWF hac
    obtain ⟨I,rp,O,hGate,hDim,hEmit,_,hSparse,hiff⟩:=uniform_gate_sparse_reduction M HV m m q hWF
    exact ⟨I,rp,O,⟨hGate,hDim,hEmit,hSparse⟩,hiff.mpr (h m q hWF hac)⟩

theorem tagged_rank_implies_TV0 (M:Model)(HV:Satisfies M V0.Axiom)
    (ht:TaggedRankTotal M):Satisfies M TV0Axiom:=by
  apply acyclic_geometric_implies_TV0 M HV
  intro m q hWF hac
  obtain ⟨D,k,O,hI,hiff⟩:=ATG.PaperIVBalanced1095.chart_gate_rank M HV m m q hWF
  exact ⟨D,k,O,hI,hiff,hiff.mpr ((tagged_rank_total_iff_gate_total M HV).mp ht m q hWF hac)⟩

#print axioms standard_tagged_rank_total
#print axioms tagged_rank_omission
#print axioms tagged_rank_total_iff_gate_total
#print axioms tagged_rank_implies_TV0
end ATG.PaperIVMCVPTaggedBoundary1098
