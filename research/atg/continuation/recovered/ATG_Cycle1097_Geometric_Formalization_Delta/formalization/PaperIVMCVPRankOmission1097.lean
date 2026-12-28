import PaperIVMCVPEmitter1097

/-! Semantic geometric consequence of the exact compiler. The predicate
AcyclicGeometricTotal is a model-level target, not yet a closed uniform
first-order geometric totality sentence. -/
namespace ATG.PaperIVMCVPRankOmission1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms ATG.MonotoneTV0
open ATG.PaperIVBalanced1083 ATG.PaperIVBalanced1082 ATG.PaperIVBalanced1079
open ATG.PaperIVMCVPEmitter1097 ATG.PaperIVMCVPAddress1097

def AcyclicGeometricTotal (M:Model):Prop :=
  ∀ m q, GateWF M m m q → AcyclicRows M m q →
    ∃ D k O, Eval M (numEnv D k) (strEnv O O) sparseInput ∧
      (Holds M (numEnv D k) (fun _=>O) sparseRankOnly ↔ ∃ W,GateWitness M m m q W) ∧
      Holds M (numEnv D k) (fun _=>O) sparseRankOnly

theorem acyclic_geometric_implies_TV0 (M:Model)(HV:Satisfies M V0.Axiom)
    (hT:AcyclicGeometricTotal M):Satisfies M TV0Axiom:=by
  intro p hp n s
  rcases hp with h|rfl
  · exact HV p h n s
  · let g:=n 0
    let d:=n 1
    let m:=rowCount M g d
    obtain ⟨q,_,hWF,hacyc,hRows⟩:=emit_mcvp_rows M HV (s 0) (s 1) (s 2) g d
    obtain ⟨D,k,O,_,hiff,hRank⟩:=hT m q hWF hacyc
    obtain ⟨W,hW⟩:=hiff.mp hRank
    obtain ⟨Y,hY⟩:=ATG.PaperIVMCVPAssembly1096.layer_rows_to_mcvp M HV m m g d q
      (s 0) (s 1) (s 2) W hRows hW
    exact ⟨Y,(mcvpView_exact M n (ATG.TwoSorted.push Y s)).mpr hY⟩

theorem model_omits_rank_witness (M:Model)(HV:Satisfies M V0.Axiom)
    (hNot:¬Satisfies M TV0Axiom):
    ∃ m q D k O, GateWF M m m q ∧ AcyclicRows M m q ∧
      Eval M (numEnv D k) (strEnv O O) sparseInput ∧
      (Holds M (numEnv D k) (fun _=>O) sparseRankOnly ↔ ∃ W,GateWitness M m m q W) ∧
      ¬Holds M (numEnv D k) (fun _=>O) sparseRankOnly :=by
  classical
  have hFail:∃ g d E G I, ¬∃ Y,MCVPView M g d E G I Y:=by
    by_contra! h
    apply hNot
    intro p hp n s
    rcases hp with hV|rfl
    · exact HV p hV n s
    · obtain ⟨Y,hY⟩:=h (n 0) (n 1) (s 0) (s 1) (s 2)
      exact ⟨Y,(mcvpView_exact M n (ATG.TwoSorted.push Y s)).mpr hY⟩
  obtain ⟨g,d,E,G,I,hFail⟩:=hFail
  obtain ⟨q,D,k,O,_,hWF,hacyc,hI,hiff,hImp⟩:=emit_mcvp_rank M HV E G I g d
  exact ⟨rowCount M g d,q,D,k,O,hWF,hacyc,hI,hiff,fun h=>hFail (hImp h)⟩
#print axioms acyclic_geometric_implies_TV0
#print axioms model_omits_rank_witness
end ATG.PaperIVMCVPRankOmission1097
