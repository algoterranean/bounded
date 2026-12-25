import PaperIVBalancedCmpOptimal1085
import PaperIVBalancedCompareState1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- Exact auxiliary-value interface for merging the prefix comparison
word into the enlarged valuation. The merger must preserve old wire
coordinates; none of the old source cost outputs may be changed. -/
def CmpAuxReady (M:Model) (rp w:M.Num) (A B Q W:M.Str) : Prop :=
  (∀ i,M.le i w→(M.bit (auxM M rp i M.zero) W↔M.bit i Q)) ∧
  ∀ i,strict M i w→
    (M.bit (auxM M rp i M.one) W↔Xor (M.bit i A) (M.bit i B)) ∧
    (M.bit (auxM M rp i (nv M 2)) W↔Xor (M.bit i B) (M.bit i Q)) ∧
    (M.bit (auxM M rp i (nv M 3)) W↔Xor (M.bit i A) (M.bit i B) ∧ Xor (M.bit i B) (M.bit i Q))

theorem comparator_trace_from_aux (M:Model) (HV:Satisfies M V0.Axiom)
    (rp r w:M.Num) (s:SEnv M) (Wold W A B Q:M.Str)
    (hD:suc M rp=blockAreaM M r)
    (hWF:CostWF M r w s)
    (hpreserve:∀ v,M.le v rp→(M.bit v W↔M.bit v Wold))
    (hA:∀ i,strict M i w→(M.bit i A↔costAt M r i (nv M 2) s Wold))
    (hB:∀ i,strict M i w→(M.bit i B↔costAt M r i M.one s Wold))
    (hQ0:¬M.bit M.zero Q) (hQw:¬M.bit w Q)
    (hQ:∀ i,strict M i w→(M.bit (suc M i) Q↔
      ((M.bit i A↔M.bit i B)∧M.bit i Q)∨(¬M.bit i A∧M.bit i B)))
    (haux:CmpAuxReady M rp w A B Q W) :
    CmpTrace M rp r w s W := by
  let F:=basic_facts M HV s
  obtain ⟨hstate,haux⟩:=haux
  refine ⟨fun h=>hQ0 ((hstate _ (F.B9 _)).mp h),fun h=>hQw ((hstate _ (le_refl F _)).mp h),?_⟩
  intro i hi v hv hsel
  have hbound (g:M.Num) (hg:M.le g (nv M 2)) :
      M.le (blockWireM M r g v) rp := by
    have h:=block_wire_bound M HV s r g v hg hv
    rw [←hD] at h
    exact (F.B11 _ _).mpr h
  have haC:CostBit M r i (nv M 2) (blockWireM M r (nv M 2) v) s:=⟨v,hv,hsel,rfl⟩
  have hbC:CostBit M r i M.one (blockWireM M r M.one v) s:=⟨v,hv,hsel,rfl⟩
  have ha: M.bit i A↔M.bit (blockWireM M r (nv M 2) v) W :=
    ((hA i hi).trans (cost_bit_unique M r w i (nv M 2) _ s Wold hWF hi haC)).trans
      (hpreserve _ (hbound _ (le_refl F _))).symm
  have hb: M.bit i B↔M.bit (blockWireM M r M.one v) W :=
    ((hB i hi).trans (cost_bit_unique M r w i M.one _ s Wold hWF hi hbC)).trans
      (hpreserve _ (hbound _ (slot_one_le_two M HV s))).symm
  have hOld:=hstate i hi.1
  have hNext:=hstate (suc M i) (suc_le_of_strict F _ _ hi)
  obtain ⟨hd,he,hf⟩:=haux i hi
  unfold CmpLocal
  refine ⟨?_,?_,?_,?_⟩
  · rw [←ha,←hb]
    exact hd
  · rw [←hb,hOld]
    exact he
  · rw [hd,he]
    exact hf
  · rw [hNext,hOld,hf,hQ i hi]
    exact (comparator_four_step (M.bit i A) (M.bit i B) (M.bit i Q)
      (Xor (M.bit i A) (M.bit i B)) (Xor (M.bit i B) (M.bit i Q))
      (Xor (M.bit i A) (M.bit i B) ∧ Xor (M.bit i B) (M.bit i Q))
      (Xor (M.bit i Q) (Xor (M.bit i A) (M.bit i B) ∧ Xor (M.bit i B) (M.bit i Q)))
      Iff.rfl Iff.rfl Iff.rfl Iff.rfl).symm

end ATG.PaperIVBalanced1085
