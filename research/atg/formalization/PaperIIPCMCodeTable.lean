import PaperIIPCMCodeParse
import PaperIIPCMPermitTableFull
import PaperIIPCMRecordCanonical
set_option maxHeartbeats 350000
namespace ATG.PaperII.PCMCodeTable
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack PCMRecordCanonical
open PCMCodeRows PCMCodeShape PCMPermitTableAlgebra

/-- Actual original machine row table, dynamically sliced from its exact
physical marked code. For legal E this is the complete list of actual
code records, not a separately supplied oracle. -/
def rows (k:Kind):Word→Word:=tableOf (rowRecord k) (PCMCodeParse.rowBound k) id

theorem rows_rep (k:Kind):WRep (rows k):=
  tableOf_rep PCMPermitTableFull.table _ _ _ (rowRecord_rep k) (PCMCodeParse.rowBound_rep k) PCMIdentity.identity_rep

theorem beValue_inj_width (a b:Word) (h:a.length=b.length) (hv:beValue a=beValue b):a=b:=by
  induction a generalizing b with
  | nil=>exact (List.length_eq_zero_iff.mp (by simpa using h.symm)).symm
  | cons x a ih=>
    cases b with
    | nil=>simp at h
    | cons y b=>
      have he:a.length=b.length:=by simpa using h
      have ha:=beValue_bound a
      have hb:=beValue_bound b
      rw [he] at ha
      cases x <;> cases y <;> simp [beValue,bitNat,he] at hv ⊢
      · exact ih _ he hv
      · omega
      · omega
      · exact ih _ he (by omega)

theorem beBits_roundtrip (a:Word):beBits a.length (beValue a)=a:=by
  apply beValue_inj_width
  · exact beBits_length _ _
  · exact beBits_value _ _ (beValue_bound a)

theorem code_row_literal (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    rowRecord k (input q D i)=codeRecord q (rowFrom k q D i) :=by
  rw [rowRecord_exact k q D i h hD hi]
  let a:=(D.drop (i*rowWidth k q)).take (rowWidth k q)
  have hl:a.length=rowWidth k q:=by
    change ((D.drop (i*rowWidth k q)).take (rowWidth k q)).length=rowWidth k q
    rw [←chunk_exact k q D i h hD hi]
    exact chunk_length k q D i h hD hi
  have hdest:(a.take (width q)).length=width q:=by rw [List.length_take,hl,rowWidth];omega
  have haction (j:Nat) (hj:j<fields k):((a.drop (width q+2*j)).take 2).length=2:=by
    rw [List.length_take,List.length_drop,hl,rowWidth];omega
  unfold codeRecord rowFrom
  change encode (a.take (width q)::(List.range (fields k)).map (fun j=>(a.drop (width q+2*j)).take 2)) =
    encode (beBits (width q) (beValue (a.take (width q)))::((List.range (fields k)).map
      (fun j=>beValue ((a.drop (width q+2*j)).take 2))).map (beBits 2))
  have hd:beBits (width q) (beValue (a.take (width q)))=a.take (width q):=by
    simpa only [hdest] using beBits_roundtrip (a.take (width q))
  rw [hd,List.map_map]
  have hMap:(List.range (fields k)).map (fun j=>(a.drop (width q+2*j)).take 2)=
    (List.range (fields k)).map (fun j=>beBits 2 (beValue ((a.drop (width q+2*j)).take 2))):=by
    apply List.map_congr_left
    intro j hj
    have hlen:=haction j (List.mem_range.mp hj)
    simpa only [hlen] using (beBits_roundtrip ((a.drop (width q+2*j)).take 2)).symm
  rw [hMap]
  rfl

set_option maxHeartbeats 500000 in
theorem rows_exact (k:Kind) (E:Word) (C:Code) (h:parseMarked k E=some C):
    rows k E=encode (C.rows.map (codeRecord C.q)) :=by
  obtain ⟨D,hE,hq,hD,hrows,hall⟩:=parseMarked_exact h
  have hsc:0<scans k:=by cases k <;> decide
  have hrw:0<rowWidth k C.q:=by unfold rowWidth width;omega
  have hCap:C.q≤D.length:=by rw [hD];exact (Nat.le_mul_of_pos_right _ hsc).trans (Nat.le_mul_of_pos_right _ hrw)
  have hqW:qWord E=List.replicate C.q true:=by
    rw [hE]
    simpa [List.append_assoc] using qWord_literal C.q D hCap
  have hb:(PCMCodeParse.rowBound k E).length+1=C.q*scans k:=by
    have he:=(dimensions k E).2.2.1
    rw [hqW,List.length_replicate] at he
    rw [PCMCodeParse.rowBound,PCMRecordHeadStep.predWord_tail,List.length_tail,he]
    have hh:=Nat.mul_pos hq hsc
    omega
  have hE':E=mark (List.replicate C.q true++[false]++D):=by simpa [List.append_assoc] using hE
  have hm:(List.range (C.q*scans k)).map (fun i=>rowRecord k (pairRaw (List.replicate i true) E))=
    (List.range (C.q*scans k)).map (fun i=>codeRecord C.q (rowFrom k C.q D i)):=by
    apply List.map_congr_left
    intro i hi
    have hI:i<C.q*scans k:=List.mem_range.mp hi
    rw [hE']
    exact code_row_literal k C.q D i hCap hD hI
  unfold rows
  rw [tableOf_exact,hb,hrows]
  simp only [id_eq,bodyRows,List.map_map,Function.comp_def]
  rw [hm]

#print axioms rows_rep
#print axioms beValue_inj_width
#print axioms beBits_roundtrip
#print axioms code_row_literal
#print axioms rows_exact
end ATG.PaperII.PCMCodeTable
