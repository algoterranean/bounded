import PaperIVMCVPRowBounds1097
import PaperIVMCVPRowUnique1097
import PaperIVBalancedChartEval1095

namespace ATG.PaperIVMCVPEmitter1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIV0Arith
open ATG.PaperIVBalanced1083 ATG.PaperIVBalanced1082 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1095
open ATG.PaperIVMCVPAssembly1096 ATG.PaperIVMCVPRowSyntax1097 ATG.PaperIVMCVPRowEmit1097 ATG.PaperIVMCVPRowLookup1097 ATG.PaperIVMCVPLocalRows1097
open ATG.PaperIVMCVPAddress1097 ATG.PaperIVMCVPRowBounds1097 ATG.PaperIVMCVPRowUnique1097
set_option maxHeartbeats 3000000

/-- A chart-only acyclic circuit has chart wire 0, and every driven
wire k+1 reads only wires in the prefix 0..k. -/
def AcyclicRows (M:Model)(m:M.Num)(q:SEnv M):Prop :=
  ∀ k,strict M k m→∀ a b c,M.le a m→M.le b m→M.le c m→Triple M m k a b c q→
    M.le a k∧M.le b k∧c=suc M k

theorem emitted_acyclic (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d:M.Num)(q:SEnv M)
    (he:Emit M E G I g d (rowCount M g d) (rowCount M g d) q)
    (hU:RowsUnique M E G I g d):AcyclicRows M (rowCount M g d) q:=by
  let m:=rowCount M g d
  have hB:=row_bounds M HV E G I g d
  have hCover:=row_cover M HV E G I g d
  intro k hk a b c ha hb hc htr
  obtain ⟨a',b',c',tag,hrow⟩:=hCover k hk
  have haeq:a=a':=(emitted_cell_exact M HV E G I g d m m q he hB hU k a' b' c' tag a hrow ha 0 (by decide)).mp htr.1
  have hbeq:b=b':=(emitted_cell_exact M HV E G I g d m m q he hB hU k a' b' c' tag b hrow hb 1 (by decide)).mp htr.2.1
  have hceq:c=c':=(emitted_cell_exact M HV E G I g d m m q he hB hU k a' b' c' tag c hrow hc 2 (by decide)).mp htr.2.2
  obtain ⟨_,h1,h2,h3,_⟩:=row_topological M HV E G I g d k a' b' c' tag hrow
  exact ⟨haeq ▸ h1,hbeq ▸ h2,hceq.trans h3⟩

theorem emit_mcvp_rows (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d:M.Num):
    let m:=rowCount M g d
    ∃ q,Emit M E G I g d m m q∧GateWF M m m q∧AcyclicRows M m q∧LayerRows M m m g d q E G I:=by
  let m:=rowCount M g d
  have hU:RowsUnique M E G I g d:=by
    intro k a b c tag a' b' c' tag' h h'
    exact layer_rows_unique HV (dataEnv E G I) E G I g d k a b c tag a' b' c' tag' h h'
  obtain ⟨q,he⟩:=emit_raw_tables M HV E G I g d m m
  have hB:=row_bounds M HV E G I g d
  have hCover:=row_cover M HV E G I g d
  exact ⟨q,he,emitted_GateWF M HV E G I g d m m q he hB hU hCover,emitted_acyclic M HV E G I g d q he hU,
    local_rows M HV E G I g d m m q he hB hU⟩

theorem emit_mcvp_rank (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d:M.Num):
    let m:=rowCount M g d
    ∃ q D k O,Emit M E G I g d m m q∧GateWF M m m q∧AcyclicRows M m q∧
      Eval M (numEnv D k) (strEnv O O) sparseInput ∧
      (Holds M (numEnv D k) (fun _=>O) sparseRankOnly↔∃ W,GateWitness M m m q W)∧
      (Holds M (numEnv D k) (fun _=>O) sparseRankOnly→∃ Y,MCVPView M g d E G I Y) :=by
  let m:=rowCount M g d
  obtain ⟨q,hEmit,hWF,hacyc,hRows⟩:=emit_mcvp_rows M HV E G I g d
  obtain ⟨D,k,O,hI,hiff⟩:=chart_gate_rank M HV m m q hWF
  refine ⟨q,D,k,O,hEmit,hWF,hacyc,hI,hiff,?_⟩
  intro h
  obtain ⟨W,hW⟩:=hiff.mp h
  exact layer_rows_to_mcvp M HV m m g d q E G I W hRows hW

#print axioms emitted_acyclic
#print axioms emit_mcvp_rows
#print axioms emit_mcvp_rank
end ATG.PaperIVMCVPEmitter1097
