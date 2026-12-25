import PaperIIPCMWireFields
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMWireFields
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordSlices PCMTraceDims PCMCodecTotal

theorem flatten_bounds (L:List Word) (j:Nat) (hj:j<L.length):
    ((L.take j).map List.length).sum+(L[j]).length≤L.flatten.length :=by
  induction L generalizing j with
  | nil=>simp at hj
  | cons a L ih=>
    cases j with
    | zero=>simp
    | succ j=>
      have hj':j<L.length:=by simpa using hj
      have H:=ih j hj'
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,List.getElem_cons_succ,List.flatten_cons,List.length_append]
      omega

/-- Actual native field extraction on a genuine packed trace. -/
theorem wirePart_exact (k:Kind) (q:Nat) (F:Word) (T i j:Nat) (w:Word)
    (R:List Word) (Z:List WireRow) (h:unpackTrace k q F.length T w=some (R,Z))
    (hi:i≤T) (hj:j<4+2*tapes k):
    let x:=data q F T w i
    let z:=Z.getD i (encodeWire k q F.length T (initial k none T))
    wirePart k j x=(physicalFields z).getD j [] :=by
  dsimp only
  let x:=data q F T w i
  let z:=Z.getD i (encodeWire k q F.length T (initial k none T))
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hZ:(listCodec (wireCodec k q F.length T) (T+1)).good Z:=hg.2
  obtain ⟨hZlen,hgood⟩:=(listCodec_good _ _ _).mp hZ
  have hzi:i<Z.length:=by omega
  have hzmem:z∈Z:=by simp [z,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hzi]
  have hz:(wireCodec k q F.length T).good z:=hgood z hzmem
  have hraw:rowRaw k x=(physicalFields z).flatten:=by
    rw [(unpacked_slices k q F T i w R Z h hi).2,physicalFields_flatten _ _ _ _ _ hz]
  have hmap:(fieldSizes k).map (fun f=>(f x).length)=(physicalFields z).map List.length:=
    fields_lengths k q F T i w z hz
  have hjf:j<(fieldSizes k).length:=by rw [fieldSizes_length];exact hj
  have hjp:j<(physicalFields z).length:=by rw [physicalFields_length _ _ _ _ _ hz];exact hj
  have hlen:(fieldLen k j x).length=((physicalFields z)[j]).length:=by
    have H:=congrArg (fun l:List Nat=>l[j]?.getD 0) hmap
    simpa [fieldLen,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem hjf,List.getElem?_eq_getElem hjp] using H
  have hoff:(fieldOffset k j x).length=(((physicalFields z).take j).map List.length).sum:=by
    rw [fieldOffset,sumWord_len]
    have H:=congrArg (fun l:List Nat=>(l.take j).sum) hmap
    simpa [List.map_take] using H
  have hb:=flatten_bounds (physicalFields z) j hjp
  have hO:(fieldOffset k j x).length≤(rowRaw k x).length:=by rw [hoff,hraw];omega
  have hL:(fieldLen k j x).length≤(dropBy (fieldOffset k j) (rowRaw k) x).length:=by
    rw [dropBy_exact _ _ _ hO,List.length_drop,hoff,hlen,hraw]
    omega
  change wirePart k j x=_
  rw [wirePart,takeBy_exact _ _ _ hL,dropBy_exact _ _ _ hO,hoff,hlen,hraw,flatten_slice _ j hjp]
  change (physicalFields z)[j]=(physicalFields z).getD j []
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjp]

theorem wireRecord_exact (k:Kind) (q:Nat) (F:Word) (T i:Nat) (w:Word)
    (R:List Word) (Z:List WireRow) (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i≤T):
    wireRecord k (data q F T w i)=encode (physicalFields
      (Z.getD i (encodeWire k q F.length T (initial k none T)))):=by
  let x:=data q F T w i
  let z:=Z.getD i (encodeWire k q F.length T (initial k none T))
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hZ:(listCodec (wireCodec k q F.length T) (T+1)).good Z:=hg.2
  obtain ⟨hZlen,hgood⟩:=(listCodec_good _ _ _).mp hZ
  have hzi:i<Z.length:=by omega
  have hzmem:z∈Z:=by simp [z,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hzi]
  have hz:(wireCodec k q F.length T).good z:=hgood z hzmem
  have hlen:(physicalFields z).length=4+2*tapes k:=physicalFields_length _ _ _ _ _ hz
  change wireRecord k x=encode (physicalFields z)
  unfold wireRecord packFields
  congr 1
  simp only [List.map_map]
  apply List.ext_getElem
  · simp [hlen]
  · intro j hj hj'
    have hJ:j<4+2*tapes k:=by simpa using hj
    rw [List.getElem_map,List.getElem_range]
    change wirePart k j x=(physicalFields z)[j]
    rw [wirePart_exact k q F T i j w R Z h hi hJ]
    change (physicalFields z).getD j []=(physicalFields z)[j]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']

#print axioms flatten_bounds
#print axioms wirePart_exact
#print axioms wireRecord_exact
end ATG.PaperII.PCMWireFields
