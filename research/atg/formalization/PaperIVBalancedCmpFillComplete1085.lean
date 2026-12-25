import PaperIVBalancedCmpTraceComplete1085
import PaperIVBalancedCmpFill1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- For any actual nonimproving selected-cost valuation of the old
circuit, construct a literal expanded valuation with its comparator
trace and canonical marker, preserving all old wire coordinates. -/
theorem cmp_trace_extend (M:Model) (HV:Satisfies M V0.Axiom)
    (rp r w:M.Num) (s:SEnv M) (U:M.Str)
    (hD:suc M rp=blockAreaM M r)
    (hWF:CostWF M r w s) (hU:M.bit M.zero U)
    (hNon:¬SelectedLess M r w s U) :
    ∃ W,VLayout M (cmpMaxM M rp w) W ∧
      (∀ v,M.le v rp→(M.bit v W↔M.bit v U)) ∧ CmpTrace M rp r w s W := by
  let F:=basic_facts M HV s
  obtain ⟨A,hA,hAe⟩:=collect_cost_output M HV r w (nv M 2) s U
  obtain ⟨B,hB,hBe⟩:=collect_cost_output M HV r w M.one s U
  have hNo : ¬LexLess M A B w := fun hh=>hNon ((selected_less_exact M r w s U A B
    (fun i hi=>⟨hAe i hi,hBe i hi⟩)).mp hh)
  obtain ⟨Q,hLen,hQ0,hQw,hQ⟩:=lexical_state_nonimproving M HV A B w hNo
  obtain ⟨W,hLayout,hOld,hState,hFill⟩:=fill_exists M HV rp w U Q A B hU
  refine ⟨W,hLayout,hOld,comparator_trace_from_aux M HV rp r w s U W A B Q hD hWF hOld hAe hBe hQ0 hQw hQ ?_⟩
  refine ⟨hState,?_⟩
  intro i hi
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have h21:=slot_two_ne_one M HV s
  have h30:nv M 3≠M.zero:=nv_ne F 3 0 (by decide)
  have h31:nv M 3≠M.one := by
    have h1:nv M 1=M.one:=zero_add F HV s _
    rw [←h1]; exact nv_ne F 3 1 (by decide)
  have h32:=nv_ne F 3 2 (by decide)
  have h1:=le_trans F HV s _ _ _ (slot_one_le_two M HV s) (nv_le F 2 3 (by decide))
  have hd:=hFill i hi M.one h1 h01.symm
  have he:=hFill i hi (nv M 2) (nv_le F 2 3 (by decide)) h20
  have hf:=hFill i hi (nv M 3) (le_refl F _) h30
  simp [FillValue,Ne.symm h21,Ne.symm h31] at hd
  simp [FillValue,h21,Ne.symm h32] at he
  simp [FillValue,h31,h32] at hf
  exact ⟨hd,he,hf⟩

end ATG.PaperIVBalanced1085
