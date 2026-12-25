import PaperIIPCMTraceDims
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMTraceDims
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMRecordSlices PCMRecordLengthOrder PCMUnaryProduct PCMEnum PCMCodecTotal

/-- Real rank prefix and selected chronological row of the exact
original marked packed trace. No copied list of supplied rows. -/
theorem rank_raw_exact (k:Kind) (q:Nat) (F:Word) (T i:Nat) (R:List Word) (Z:List WireRow)
    (hg:(packedCodec k q F.length T).good (R,Z)):
    rankRaw (data q F T (packTrace k q F.length T R Z) i)=R.flatten := by
  let raw:=(packedCodec k q F.length T).encode (R,Z)
  let x:=data q F T (mark raw) i
  have h3:nth 3 x=mark raw:=nth_encode _ _ (by simp)
  have hm:traceRaw x=raw:=by simp [traceRaw,h3,strip,unmark_mark]
  have hL:(rankLength x).length=(q+2)*width q:=(exact_dims k q F T (mark raw) i).1
  have hr: (listCodec (bitsCodec (width q)) (q+2)).good R:=hg.1
  have hdim:(listCodec (bitsCodec (width q)) (q+2)).size=(q+2)*width q:=by simp [listCodec_size,bitsCodec]
  have hlen:raw.length=(packedCodec k q F.length T).size:=(packedCodec k q F.length T).encode_size _ hg
  have hh:(rankLength x).length≤(traceRaw x).length:=by rw [hL,hm,hlen,packedCodec_size];omega
  change rankRaw x=_
  rw [rankRaw,takeBy_exact _ _ _ hh,hL,hm,←hdim]
  change (((listCodec (bitsCodec (width q)) (q+2)).encode R++
    (listCodec (wireCodec k q F.length T) (T+1)).encode Z).take
      (listCodec (bitsCodec (width q)) (q+2)).size)=_
  rw [codec_take_append _ _ hr,list_concat _ _ _ ((listCodec_good _ _ _).mp hr).1]
  simp [bitsCodec]

theorem packed_row_exact (k:Kind) (q:Nat) (F:Word) (T i:Nat) (R:List Word) (Z:List WireRow)
    (hg:(packedCodec k q F.length T).good (R,Z)) (hi:i≤T):
    rowRaw k (data q F T (packTrace k q F.length T R Z) i)=
      (wireCodec k q F.length T).encode (Z.getD i (encodeWire k q F.length T (initial k none T))) := by
  let raw:=(packedCodec k q F.length T).encode (R,Z)
  have hlen:raw.length=(packedCodec k q F.length T).size:=(packedCodec k q F.length T).encode_size _ hg
  have hR:(listCodec (bitsCodec (width q)) (q+2)).good R:=hg.1
  have hZ:(listCodec (wireCodec k q F.length T) (T+1)).good Z:=hg.2
  have hZlen:Z.length=T+1:=((listCodec_good _ _ _).mp hZ).1
  have hdim:(listCodec (bitsCodec (width q)) (q+2)).size=(q+2)*width q:=by simp [listCodec_size,bitsCodec]
  change rowRaw k (data q F T (mark raw) i)=_
  rw [physical_row_slice k q F T i raw hlen hi,←hdim,←List.drop_drop]
  change (((((listCodec (bitsCodec (width q)) (q+2)).encode R++
    (listCodec (wireCodec k q F.length T) (T+1)).encode Z).drop
      (listCodec (bitsCodec (width q)) (q+2)).size).drop
      (i*(wireCodec k q F.length T).size)).take (wireCodec k q F.length T).size)=_
  rw [codec_drop_append _ _ hR,list_slice _ _ _ hZ i (by omega)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:i<Z.length)]

/-- When the original packed decoder succeeds, native raw row and rank
slices are exactly the recovered physical words of the original codec. -/
theorem unpacked_slices (k:Kind) (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i≤T):
    rankRaw (data q F T w i)=R.flatten ∧
    rowRaw k (data q F T w i)=(wireCodec k q F.length T).encode
       (Z.getD i (encodeWire k q F.length T (initial k none T))) := by
  obtain ⟨hg,rfl⟩:=unpackTrace_exact.mp h
  exact ⟨rank_raw_exact k q F T i R Z hg,packed_row_exact k q F T i R Z hg hi⟩

#print axioms rank_raw_exact
#print axioms packed_row_exact
#print axioms unpacked_slices
end ATG.PaperII.PCMTraceDims
