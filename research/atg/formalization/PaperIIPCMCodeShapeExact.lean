import PaperIIPCMCodeShape
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMCodeShape
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordHeadStep PCMRecordLocal PCMRecordFields ConePack PCMEnum

theorem qWord_literal (q:Nat) (D:Word) (h:q≤D.length):
    qWord (mark (List.replicate q true++[false]++D))=List.replicate q true:=by
  unfold qWord unaryOf
  change List.replicate (left (strip (mark (List.replicate q true++[false]++D)))).length true=List.replicate q true
  rw [show strip (mark (List.replicate q true++[false]++D))=List.replicate q true++[false]++D by simp [strip,unmark_mark]]
  rw [PCMLeft.left_semantics,(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
  simp [h,List.length_take,Nat.min_eq_left h]

theorem body_literal (q:Nat) (D:Word) (h:q≤D.length):
    body (mark (List.replicate q true++[false]++D))=D:=by
  let E:=mark (List.replicate q true++[false]++D)
  have hq:qWord E=List.replicate q true:=qWord_literal _ _ h
  have hs:strip E=List.replicate q true++[false]++D:=by simp [E,strip,unmark_mark]
  have hlen:(qPlus E).length≤(strip E).length:=by simp [qPlus,hq,hs]
  change body E=D
  rw [body,dropBy_exact _ _ _ hlen,hs]
  simp [qPlus,hq,List.drop_append]

theorem dimensions (k:Kind) (E:Word):
    let q:=(qWord E).length
    (widthW E).length=width q ∧ (rowWidthW k E).length=rowWidth k q ∧
      (rowsW k E).length=q*scans k ∧ (bodyWidth k E).length=q*scans k*rowWidth k q:=by
  intro q
  have hw:(widthW E).length=width q:=by simpa [widthW,q] using ordinal_width q
  have hr:(rowWidthW k E).length=rowWidth k q:=by rw [rowWidthW,addWord_len,hw];simp [rowWidth]
  have hrows:(rowsW k E).length=q*scans k:=by rw [rowsW,mulWord_len];simp [q]
  exact ⟨hw,hr,hrows,by rw [bodyWidth,mulWord_len,hrows,hr]⟩

theorem shape_exact (k:Kind) (E:Word):
    shape k E=true ↔ ∃ q D,E=mark (List.replicate q true++[false]++D) ∧
      0<q ∧ D.length=q*scans k*rowWidth k q := by
  unfold shape positiveQ rebuiltOK bodyLengthOK
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq,eqW_exact,lengthEq,left_pair,right_pair]
  constructor
  · have hDims:=(dimensions k E).2.2.2
    intro ⟨⟨hpos,he⟩,hlen⟩
    let q:=(qWord E).length
    have hq:qWord E=List.replicate q true:=by simp [qWord,unaryOf,q]
    refine ⟨q,body E,?_,?_,?_⟩
    · exact he.symm.trans (by unfold rebuilt;rw [hq])
    · by_contra h;apply hpos;rw [hq,show q=0 by omega];rfl
    · rw [hDims] at hlen
      exact hlen.symm
  · rintro ⟨q,D,rfl,hq,hD⟩
    have hsc:0<scans k:=by cases k <;> decide
    have hrw:0<rowWidth k q:=by unfold rowWidth width;omega
    have hCap:q≤D.length:=by
      rw [hD]
      exact (Nat.le_mul_of_pos_right q hsc).trans (Nat.le_mul_of_pos_right _ hrw)
    let E:=mark (List.replicate q true++[false]++D)
    have hQ:qWord E=List.replicate q true:=qWord_literal q D hCap
    have hB:body E=D:=body_literal q D hCap
    have hL:=(dimensions k E).2.2.2
    rw [hQ,List.length_replicate] at hL
    change ((qWord E≠[])∧rebuilt E=E)∧(bodyWidth k E).length=(body E).length
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [hQ]
      simp [show q≠0 by omega]
    · unfold rebuilt E
      rw [show qWord (mark (List.replicate q true++[false]++D))=List.replicate q true from hQ,
        show body (mark (List.replicate q true++[false]++D))=D from hB]
    · rw [hL,hB,hD]
#print axioms qWord_literal
#print axioms body_literal
#print axioms dimensions
#print axioms shape_exact
end ATG.PaperII.PCMCodeShape
