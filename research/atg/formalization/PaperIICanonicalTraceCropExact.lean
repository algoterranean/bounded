import PaperIICanonicalTraceCrop
set_option maxHeartbeats 3000000
set_option maxRecDepth 2500
namespace ATG.PaperII.CanonicalTraceCrop
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordSlices
open PCMTraceDims PCMTraceFirstState PCMTraceStateAt PCMWireFields ConePack
open CanonicalRecords CanonicalBounded FairProducer
open Loader (Legal serialize_exact makeChain_getD_at)

theorem oneHot_crop (t extra i:Nat):
    (oneHot (t+1+extra) i).take (t+1)=oneHot (t+1) i :=by
  apply List.ext_getElem
  · simp [oneHot,List.length_take,Nat.min_eq_left (by omega:t+1≤t+1+extra)]
  · intro j hj hj'
    simp [oneHot,List.getElem_take,List.getElem_map,List.getElem_range]

theorem flatTruncate (xs:List Nat) (t extra:Nat) (h:xs.length=t+1):
    (((xs++List.replicate extra 0).map (beBits 2)).flatten).take (2*(t+1))=
      (xs.map (beBits 2)).flatten :=by
  have hl:((xs.map (beBits 2)).flatten).length=2*(t+1):=by
    rw [List.length_flatten,List.map_map]
    have hh:(fun a:Nat=>List.length (beBits 2 a))=(fun _=>2):=funext (beBits_length 2)
    change (List.map (fun a:Nat=>List.length (beBits 2 a)) xs).sum=_
    rw [hh]
    simp [h,Nat.mul_comm]
  rw [List.map_append,List.flatten_append,←hl]
  simp

theorem fiveList (xs:List α) (d:α) (h:xs.length=5):
    xs=[xs.getD 0 d,xs.getD 1 d,xs.getD 2 d,xs.getD 3 d,xs.getD 4 d] :=by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    have hi':i<5:=by omega
    interval_cases i <;> simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem canonical_row_at (A:Code) (F:Word) (B i:Nat) (hi:i≤B):
    ((records A F B).map (encodeWire .decision A.q F.length B)).getD i
      (encodeWire .decision A.q F.length B (initial .decision none B))=
      encodeWire .decision A.q F.length B
        (iterate (step .decision (some A) F) (initial .decision (some A) B) i) :=by
  unfold records
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  have hs:=makeChain_getD_at (step .decision (some A) F) (initial .decision (some A) B)
      (initial .decision (some A) B) B i hi
  have he:=iterate_chain (step .decision (some A) F) (initial .decision (some A) B) i
  rw [←he] at hs
  have hlen:i<(makeChain (step .decision (some A) F) (initial .decision (some A) B) B).length:=by
    simp [makeChain_length];omega
  rw [List.getElem?_eq_getElem hlen]
  simp only [Option.map_some,Option.getD_some]
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using
    congrArg (encodeWire .decision A.q F.length B) hs

theorem sourcePart_exact (A:Code) (F:Word) (B t i j:Nat) (hA:Legal .decision A)
    (hi:i≤B) (hj:j<14):
    let w:=data A.q F B (traceWord A F B) 0
    let x:=pairRaw (pairRaw w (List.replicate t true)) (List.replicate i true)
    sourcePart j x=(physicalFields (encodeWire .decision A.q F.length B
      (iterate (step .decision (some A) F) (initial .decision (some A) B) i))).getD j [] :=by
  dsimp only
  rw [sourcePart,baseData_exact,
    wirePart_exact .decision A.q F B i j _ _ _ (CanonicalTimeNative.canonical_unpack A F B hA) hi (by simpa [tapes] using hj),
    canonical_row_at A F B i hi]

/-- Exact physical crop of each head and tape field on a genuine
chronological row, proven using the already verified horizon-padding
law of the actual machine. -/
theorem crop_row_exact (A:Code) (F:Word) (B t i:Nat) (hA:Legal .decision A)
    (hi:i≤t) (ht:t≤B):
    let w:=data A.q F B (traceWord A F B) 0
    let x:=pairRaw (pairRaw w (List.replicate t true)) (List.replicate i true)
    row x=(wireCodec .decision A.q F.length t).encode
      (encodeWire .decision A.q F.length t
        (iterate (step .decision (some A) F) (initial .decision (some A) t) i)) :=by
  intro w x
  let c:=iterate (step .decision (some A) F) (initial .decision (some A) t) i
  let e:=B-t
  have hpad:iterate (step .decision (some A) F) (initial .decision (some A) B) i=pad c e:=by
    have hh:=pad_iterate .decision A F t e i (serialize_exact .decision A hA) hi
    rw [show t+e=B by dsimp [e];omega] at hh
    exact hh
  have hv:=iterate_inv .decision A F t i (serialize_exact .decision A hA)
  have hg:(wireCodec .decision A.q F.length t).good (encodeWire .decision A.q F.length t c):=encodeWire_packable hv hi
  have H: c.workHeads.length=5:=by exact hv.2.2.1
  have C: c.workCells.length=5:=by exact hv.2.2.2.2.1
  have hcells:∀ j<5,(c.workCells.getD j []).length=t+1:=by
    intro j hj
    exact (hv.2.2.2.2.2.1 _ (getD_mem (by omega : j<c.workCells.length))).1
  let hd:=fun j=>c.workHeads.getD j 0
  let cl:=fun j=>c.workCells.getD j []
  have hHeads:c.workHeads=[hd 0,hd 1,hd 2,hd 3,hd 4]:=fiveList _ _ H
  have hCells:c.workCells=[cl 0,cl 1,cl 2,cl 3,cl 4]:=fiveList _ _ C
  have htW:(shortWidth x).length=t+1:=by simp [shortWidth,cropTime,x,right_pair,left_pair]
  have htL:(longWidth x).length=2*(t+1):=by simp [longWidth,mulWord_len,htW]
  have hbig:physicalFields (encodeWire .decision A.q F.length B (pad c e))=
      [oneHot (A.q+2) c.state,oneHot (F.length+2) c.inputHead]++
      [oneHot (B+1) (hd 0),oneHot (B+1) (hd 1),oneHot (B+1) (hd 2),oneHot (B+1) (hd 3),oneHot (B+1) (hd 4)]++
      [(((cl 0)++List.replicate e 0).map (beBits 2)).flatten,
       (((cl 1)++List.replicate e 0).map (beBits 2)).flatten,
       (((cl 2)++List.replicate e 0).map (beBits 2)).flatten,
       (((cl 3)++List.replicate e 0).map (beBits 2)).flatten,
       (((cl 4)++List.replicate e 0).map (beBits 2)).flatten]++[[],[]] :=by
    simp only [physicalFields,encodeWire,pad]
    rw [hHeads,hCells]
    rfl
  have hsmall:physicalFields (encodeWire .decision A.q F.length t c)=
      [oneHot (A.q+2) c.state,oneHot (F.length+2) c.inputHead]++
      [oneHot (t+1) (hd 0),oneHot (t+1) (hd 1),oneHot (t+1) (hd 2),oneHot (t+1) (hd 3),oneHot (t+1) (hd 4)]++
      [((cl 0).map (beBits 2)).flatten,((cl 1).map (beBits 2)).flatten,
       ((cl 2).map (beBits 2)).flatten,((cl 3).map (beBits 2)).flatten,
       ((cl 4).map (beBits 2)).flatten]++[[],[]] :=by
    simp only [physicalFields,encodeWire]
    rw [hHeads,hCells]
    rfl
  have hpart (j:Nat) (hj:j<12):
      cropPart j x=(physicalFields (encodeWire .decision A.q F.length t c)).getD j [] :=by
    have hsrc:sourcePart j x=(physicalFields (encodeWire .decision A.q F.length B (pad c e))).getD j []:=by
      rw [←hpad]
      exact sourcePart_exact A F B t i j hA (hi.trans ht) (by omega)
    rw [hsmall]
    unfold cropPart
    split
    · rw [hsrc,hbig]
      interval_cases j <;> rfl
    · split
      · have hlen:(sourcePart j x).length=B+1:=by
          rw [hsrc,hbig]
          interval_cases j <;> simp [oneHot_length]
        rw [takeBy_exact _ _ _ (by rw [htW,hlen];omega),htW,hsrc,hbig]
        have hTe:B+1=t+1+e:=by dsimp [e];omega
        rw [hTe]
        interval_cases j <;> simp [oneHot_crop]
      · have hclen(k:Nat)(hk:k<5):((cl k++List.replicate e 0).map (beBits 2)).flatten.length=2*(B+1):=by
          have hh:=hcells k hk
          change (cl k).length=t+1 at hh
          simp [List.length_flatten,List.map_map,Function.comp_def,beBits_length,hh,e,Nat.mul_comm]
          omega
        have hlen:(sourcePart j x).length=2*(B+1):=by
          rw [hsrc,hbig]
          interval_cases j <;> exact hclen _ (by decide)
        rw [takeBy_exact _ _ _ (by rw [htL,hlen];omega),htL,hsrc,hbig]
        interval_cases j <;> exact flatTruncate _ _ _ (hcells _ (by decide))
  unfold row packFields
  simp only [PCMFlattenFull.flatten_encoded,List.map_map]
  change ((List.range 12).map (fun j=>cropPart j x)).flatten=(wireCodec .decision A.q F.length t).encode (encodeWire .decision A.q F.length t c)
  rw [physicalFields_flatten .decision A.q F.length t _ hg]
  have hm:((List.range 12).map (fun j=>cropPart j x))=(physicalFields (encodeWire .decision A.q F.length t c)).take 12:=by
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,List.length_take,physicalFields_length .decision A.q F.length t _ hg]
      decide
    · intro j hj hj'
      rw [List.getElem_map,List.getElem_range,List.getElem_take]
      have hj0:j<12:=by simpa using hj
      have he:=hpart j hj0
      have hj1:j<(physicalFields (encodeWire .decision A.q F.length t c)).length:=by
        rw [physicalFields_length .decision A.q F.length t _ hg];simp [tapes];omega
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj1] at he
      exact he
  rw [hm,hsmall]
  rfl

#print axioms oneHot_crop
#print axioms flatTruncate
#print axioms fiveList
#print axioms canonical_row_at
#print axioms sourcePart_exact
#print axioms crop_row_exact
end ATG.PaperII.CanonicalTraceCrop
