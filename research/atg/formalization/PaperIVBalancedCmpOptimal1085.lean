import PaperIVBalancedSelectedOptimal1085
import PaperIVBalancedCmpSem1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- Genuine accepted comparator trace entails no strict improvement of
the actual selected cost outputs in every bare V0 model. -/
theorem cmp_trace_selected_nonimproving (M:Model) (HV:Satisfies M V0.Axiom)
    (rp r w:M.Num) (s:SEnv M) (W:M.Str) (hWF:CostWF M r w s)
    (h:CmpTrace M rp r w s W) :
    ¬SelectedLess M r w s W := by
  obtain ⟨hinit,hfinal,hLocal⟩:=h
  have hstep : ∀ i,strict M i w→∀ a b,
      CostBit M r i (nv M 2) a s→CostBit M r i M.one b s→
      (M.bit (auxM M rp i M.one) W↔Xor (M.bit a W) (M.bit b W)) ∧
      (M.bit (auxM M rp i (nv M 2)) W↔Xor (M.bit b W) (M.bit (auxM M rp i M.zero) W)) ∧
      (M.bit (auxM M rp i (nv M 3)) W↔
        M.bit (auxM M rp i M.one) W ∧ M.bit (auxM M rp i (nv M 2)) W) ∧
      (M.bit (auxM M rp (suc M i) M.zero) W↔
        Xor (M.bit (auxM M rp i M.zero) W) (M.bit (auxM M rp i (nv M 3)) W)) := by
    intro i hi a b ha hb
    obtain ⟨v,hv,hs,hu⟩:=hWF i hi
    have hae := (cost_at M r w i (nv M 2) a v s hWF hi hv hs).mp ha
    have hbe := (cost_at M r w i M.one b v s hWF hi hv hs).mp hb
    rw [hae,hbe]
    exact hLocal i hi v hv hs
  obtain ⟨A,B,hA,hB,hEq,hNo⟩:=selected_cost_comparator M HV rp r w s W hWF hinit hfinal hstep
  exact fun h=>hNo ((selected_less_exact M r w s W A B hEq).mpr h)

end ATG.PaperIVBalanced1085
