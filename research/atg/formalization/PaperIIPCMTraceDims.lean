import PaperIIPCMTraceSlices
import PaperIIPCMCodecTotal
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMTraceDims
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMRecordSlices PCMRecordLengthOrder PCMUnaryProduct PCMEnum
theorem exact_dims (k:Kind) (q:Nat) (F:Word) (T:Nat) (w:Word) (i:Nat):
    let x:=data q F T w i
    (rankLength x).length=(q+2)*width q ∧
    (rowLength k x).length=(wireCodec k q F.length T).size ∧
    (traceLength k x).length=(packedCodec k q F.length T).size := by
  dsimp only
  let x:=data q F T w i
  have h0:nth 0 x=List.replicate q true:=nth_encode _ _ (by simp)
  have h1:nth 1 x=F:=nth_encode _ _ (by simp)
  have h2:nth 2 x=List.replicate T true:=nth_encode _ _ (by simp)
  have hq:(qPlus x).length=q+2:=by simp [qPlus,h0]
  have hn:(nPlus x).length=F.length+2:=by simp [nPlus,h1]
  have ht:(tPlus x).length=T+1:=by simp [tPlus,h2]
  have hw:(widthWord x).length=width q:=by simpa [widthWord,h0] using ordinal_width q
  have hr:(rankLength x).length=(q+2)*width q:=by rw [rankLength,mulWord_len,hq,hw]
  have hz:(rowLength k x).length=(wireCodec k q F.length T).size:=by
    rw [rowLength,addWord_len,addWord_len,mulWord_len,hq,hn,ht,wireCodec_size]
    cases k <;> simp [outWidth,tapes] <;> omega
  have htot:(traceLength k x).length=(packedCodec k q F.length T).size:=by
    rw [traceLength,addWord_len,mulWord_len,hr,ht,hz,packedCodec_size,wireCodec_size]
  exact ⟨hr,hz,htot⟩

theorem traceShape_exact (k:Kind) (q:Nat) (F:Word) (T:Nat) (w:Word) (i:Nat):
    traceShape k (data q F T w i)=true ↔
      ∃ raw,unmark w=some raw ∧ raw.length=(packedCodec k q F.length T).size := by
  let x:=data q F T w i
  have h3:nth 3 x=w:=nth_encode _ _ (by simp)
  have hl: (traceLength k x).length=(packedCodec k q F.length T).size:=(exact_dims k q F T w i).2.2
  change traceShape k x=true ↔ _
  unfold traceShape
  rw [Bool.and_eq_true,eqW_exact]
  simp only [PCMRecordLocal.lengthEq,left_pair,right_pair,beq_iff_eq,traceRaw,h3,hl]
  cases h:unmark w with
  | none =>
    simp [strip,h]
    intro he hs
    have h' : unmark w=some []:=by rw [←he,unmark_mark]
    rw [h] at h';contradiction
  | some raw =>
    simp [strip,h,unmark_exact h,unmark_mark,eq_comm]

theorem physical_row_slice (k:Kind) (q:Nat) (F:Word) (T i:Nat) (raw:Word)
    (hl:raw.length=(packedCodec k q F.length T).size) (hi:i≤T):
    rowRaw k (data q F T (mark raw) i)=
      (raw.drop ((q+2)*width q+i*(wireCodec k q F.length T).size)).take (wireCodec k q F.length T).size := by
  let x:=data q F T (mark raw) i
  have h3:nth 3 x=mark raw:=nth_encode _ _ (by simp)
  have h4:nth 4 x=List.replicate i true:=nth_encode _ _ (by simp)
  have hm:traceRaw x=raw:=by simp [traceRaw,h3,strip,unmark_mark]
  obtain ⟨hr,hz,hp⟩:=exact_dims k q F T (mark raw) i
  have ho:(rowOffset k x).length=(q+2)*width q+i*(wireCodec k q F.length T).size:=by
    rw [rowOffset,addWord_len,mulWord_len,hr,hz,h4,List.length_replicate,Nat.mul_comm _ i]
  have hlen:raw.length=(q+2)*width q+(T+1)*(wireCodec k q F.length T).size:=by
    rw [hl,packedCodec_size,wireCodec_size]
  have he:(q+2)*width q+(i+1)*(wireCodec k q F.length T).size≤raw.length:=by
    rw [hlen]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have ho':(rowOffset k x).length≤(traceRaw x).length:=by rw [ho,hm];nlinarith
  have htake:(rowLength k x).length≤(dropBy (rowOffset k) traceRaw x).length:=by
    rw [dropBy_exact _ _ _ ho',List.length_drop,ho,hm,hz]
    have he' : (i+1)*(wireCodec k q F.length T).size=(i*(wireCodec k q F.length T).size)+(wireCodec k q F.length T).size := by rw [Nat.add_mul,Nat.one_mul]
    omega
  change rowRaw k x=_
  rw [rowRaw,takeBy_exact _ _ _ htake,dropBy_exact _ _ _ ho',ho,hm,hz]



theorem packed_shape (k:Kind) (q:Nat) (F:Word) (T:Nat) (w:Word) (i:Nat):
    traceShape k (data q F T w i)=true ↔ (unpackTrace k q F.length T w).isSome=true := by
  rw [traceShape_exact,PCMCodecTotal.unpack_shape_exact]

#print axioms exact_dims
#print axioms traceShape_exact
#print axioms physical_row_slice
#print axioms packed_shape
end ATG.PaperII.PCMTraceDims
