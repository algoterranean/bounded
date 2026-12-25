import PaperIIPCMCodeRows
set_option maxHeartbeats 200000
namespace ATG.PaperII.PCMCodeRows
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordFields PCMRecordCompose PCMRecordCodeRow ConePack
open PCMCodeShape

theorem input_dims (k:Kind) (q:Nat) (D:Word) (i:Nat) (h:q≤D.length):
    let w:=input q D i
    bodyAt w=D ∧ (widthAt w).length=width q ∧ (rowWidthAt k w).length=rowWidth k q ∧
      (rowOffset k w).length=i*rowWidth k q := by
  intro w
  let E:=mark (List.replicate q true++[false]++D)
  have hr:right w=E:=right_pair _ _
  have hl:left w=List.replicate i true:=left_pair _ _
  have hd:body E=D:=body_literal q D h
  have hq:qWord E=List.replicate q true:=qWord_literal q D h
  have hdim:=PCMCodeShape.dimensions k E
  rw [hq,List.length_replicate] at hdim
  have hwidth:(widthAt w).length=width q:=by unfold widthAt;rw [hr];exact hdim.1
  have hrow:(rowWidthAt k w).length=rowWidth k q:=by unfold rowWidthAt;rw [hr];exact hdim.2.1
  refine ⟨by unfold bodyAt;rw [hr,hd],hwidth,hrow,?_⟩
  rw [rowOffset,mulWord_len,hl,List.length_replicate,hrow]

theorem chunk_exact (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    chunk k (input q D i)=(D.drop (i*rowWidth k q)).take (rowWidth k q) := by
  let w:=input q D i
  obtain ⟨hb,hw,hr,ho⟩:=input_dims k q D i h
  have hFit:(i+1)*rowWidth k q≤D.length:=by
    rw [hD]
    exact Nat.mul_le_mul_right _ (by omega)
  have he:(i+1)*rowWidth k q=i*rowWidth k q+rowWidth k q:=by rw [Nat.add_mul,Nat.one_mul]
  rw [he] at hFit
  have hdrop:(rowOffset k w).length≤(bodyAt w).length:=by rw [ho,hb];omega
  have htake:(rowWidthAt k w).length≤(dropBy (rowOffset k) bodyAt w).length:=by
    rw [dropBy_exact _ _ _ hdrop,List.length_drop,ho,hb,hr]
    omega
  change chunk k w=_
  rw [chunk,takeBy_exact _ _ _ htake,dropBy_exact _ _ _ hdrop,ho,hb,hr]

theorem chunk_length (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    (chunk k (input q D i)).length=rowWidth k q := by
  rw [chunk_exact _ _ _ _ h hD hi,List.length_take,List.length_drop]
  have hFit:(i+1)*rowWidth k q≤D.length:=by rw [hD];exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hFit
  exact Nat.min_eq_left (by omega)

theorem dest_exact (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    destBits k (input q D i)=((D.drop (i*rowWidth k q)).take (rowWidth k q)).take (width q) := by
  let w:=input q D i
  have hw:=(input_dims k q D i h).2.1
  have hc:=chunk_length k q D i h hD hi
  have hf:(widthAt w).length≤(chunk k w).length:=by rw [hw,hc];unfold rowWidth;omega
  change destBits k w=_
  rw [destBits,takeBy_exact _ _ _ hf,hw,chunk_exact _ _ _ _ h hD hi]

set_option maxHeartbeats 1000000 in
theorem action_exact (k:Kind) (q:Nat) (D:Word) (i j:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k) (hj:j<fields k):
    actionBits k j (input q D i)=(((D.drop (i*rowWidth k q)).take (rowWidth k q)).drop (width q+2*j)).take 2 := by
  let w:=input q D i
  have hw:=(input_dims k q D i h).2.1
  have hc:=chunk_length k q D i h hD hi
  have ho:(actionOffset j w).length=width q+2*j:=by rw [actionOffset,addWord_len,hw,List.length_replicate]
  have hd:(actionOffset j w).length≤(chunk k w).length:=by rw [ho,hc,rowWidth];omega
  have hDrop:=dropBy_exact (actionOffset j) (chunk k) w hd
  have htwo:2≤(dropBy (actionOffset j) (chunk k) w).length:=by
    rw [hDrop,List.length_drop,hc,ho,rowWidth]
    omega
  have ht:((fun _ : Word=>[true,true]) w).length≤(dropBy (actionOffset j) (chunk k) w).length:=htwo
  have hTake:=takeBy_exact (fun _ : Word =>[true,true]) (dropBy (actionOffset j) (chunk k)) w ht
  change actionBits k j w=_
  rw [actionBits,hTake,hDrop,ho,chunk_exact k q D i h hD hi]
  rfl

theorem rowRecord_exact (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    let raw:=(D.drop (i*rowWidth k q)).take (rowWidth k q)
    rowRecord k (input q D i)=encode (raw.take (width q)::(List.range (fields k)).map (fun j=>(raw.drop (width q+2*j)).take 2)) := by
  intro raw
  unfold rowRecord packFields
  simp only [List.map_cons,List.map_map,Function.comp_def]
  rw [dest_exact k q D i h hD hi]
  have he:(List.range (fields k)).map (fun j=>actionBits k j (input q D i))=
      (List.range (fields k)).map (fun j=>(raw.drop (width q+2*j)).take 2):=by
    apply List.map_congr_left
    intro j hj
    exact action_exact k q D i j h hD hi (List.mem_range.mp hj)
  rw [he]

theorem record_legality (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    codeRowCheck k (pairRaw (beBits (width q) (q+1)) (rowRecord k (input q D i)))=true ↔
      rowOK k q (rowFrom k q D i)=true := by
  rw [rowRecord_exact k q D i h hD hi,codeRowCheck_native_rank]
  let raw:=(D.drop (i*rowWidth k q)).take (rowWidth k q)
  let L:=(List.range (fields k)).map (fun j=>(raw.drop (width q+2*j)).take 2)
  have hraw:raw.length=rowWidth k q:=by
    change ((D.drop (i*rowWidth k q)).take (rowWidth k q)).length=rowWidth k q
    rw [←chunk_exact k q D i h hD hi]
    exact chunk_length k q D i h hD hi
  have hd:(raw.take (width q)).length=width q:=by rw [List.length_take,hraw,rowWidth];omega
  have hL:L.length=fields k:=by simp [L]
  have hfields:∀ a∈L,a.length=2:=by
    intro a ha
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha
    have hJ:j<fields k:=List.mem_range.mp hj
    rw [List.length_take,List.length_drop,hraw,rowWidth]
    omega
  change ((raw.take (width q)).length=width q ∧ L.length=fields k ∧
    (∀ a∈L,a.length=2) ∧ rowOK k q ⟨beValue (raw.take (width q)),L.map beValue⟩=true)↔_
  have hRow:⟨beValue (raw.take (width q)),L.map beValue⟩=rowFrom k q D i:=by
    simp [rowFrom,raw,L,List.map_map,Function.comp_def]
  rw [hRow]
  constructor
  · intro h;exact h.2.2.2
  · intro h;exact ⟨hd,hL,hfields,h⟩
#print axioms input_dims
#print axioms chunk_exact
#print axioms chunk_length
#print axioms dest_exact
#print axioms action_exact
#print axioms rowRecord_exact
#print axioms record_legality
end ATG.PaperII.PCMCodeRows
