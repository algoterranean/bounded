import PaperIIPCMTracePackedSlices
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMWireFields
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMRecordSlices PCMTraceDims PCMCodecTotal

/-- A fixed list of native length-generating programs, where numbers
q,n,T are decoded from actual unary fields and not constants. -/
def sumWord : List (Word→Word)→Word→Word
  | [],_=>[]
  | f::fs,w=>addWord f (sumWord fs) w

theorem sumWord_rep (fs:List (Word→Word)) (h:∀ f∈fs,WRep f):WRep (sumWord fs) := by
  induction fs with
  | nil=>exact ProducerBasic.const_rep []
  | cons f fs ih=>
    have hf:=h f (by simp)
    have hs:=ih (fun g hg=>h g (by simp [hg]))
    exact addWord_rep f (sumWord fs) hf hs
theorem sumWord_len (fs:List (Word→Word)) (w:Word):
    (sumWord fs w).length=(fs.map fun f=> (f w).length).sum:=by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>simp [sumWord,addWord_len,ih]

def twiceT : Word→Word:=mulWord (fun _=>[true,true]) tPlus
theorem twiceT_rep:WRep twiceT:=mulWord_rep _ _ (ProducerBasic.const_rep _) tPlus_rep
def outSize (k:Kind):Word→Word:=if k=.search then tPlus else fun _=>[]
theorem outSize_rep (k:Kind):WRep (outSize k):=by cases k <;> simp [outSize] <;> first | exact tPlus_rep | exact ProducerBasic.const_rep []

def fieldSizes (k:Kind):List (Word→Word):=
  [qPlus,nPlus]++List.replicate (tapes k) tPlus++
    List.replicate (tapes k) twiceT++[outSize k,outSize k]
theorem fieldSizes_length (k:Kind):(fieldSizes k).length=4+2*tapes k:=by simp [fieldSizes];omega
theorem fieldSizes_rep (k:Kind) (f:Word→Word) (h:f∈fieldSizes k):WRep f:=by
  simp [fieldSizes] at h
  rcases h with h|h|h|h|h
  · subst f;exact qPlus_rep
  · subst f;exact nPlus_rep
  · rw [h.2];exact tPlus_rep
  · rw [h.2];exact twiceT_rep
  · subst f;exact outSize_rep _

def fieldLen (k:Kind) (j:Nat):Word→Word:= (fieldSizes k).getD j (fun _=>[])
theorem fieldLen_rep (k:Kind) (j:Nat):WRep (fieldLen k j):=by
  unfold fieldLen
  by_cases h:j<(fieldSizes k).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact fieldSizes_rep k _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    exact ProducerBasic.const_rep []

def fieldOffset (k:Kind) (j:Nat):Word→Word:=sumWord ((fieldSizes k).take j)
theorem fieldOffset_rep (k:Kind) (j:Nat):WRep (fieldOffset k j):=
  sumWord_rep _ (fun f hf=>fieldSizes_rep k f (List.mem_of_mem_take hf))

def wirePart (k:Kind) (j:Nat):Word→Word:=
  takeBy (fieldLen k j) (dropBy (fieldOffset k j) (rowRaw k))
theorem wirePart_rep (k:Kind) (j:Nat):WRep (wirePart k j):=
  takeBy_rep _ _ (fieldLen_rep k j) (dropBy_rep _ _ (fieldOffset_rep k j) (rowRaw_rep k))

/-- Literal local wire fields: state, input, work heads, flat work
cells, output length one-hot, padded output bits. -/
def wireRecord (k:Kind):Word→Word:=packFields ((List.range (4+2*tapes k)).map (wirePart k))
theorem wireRecord_rep (k:Kind):WRep (wireRecord k):=by
  apply packFields_rep
  intro f hf
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hf
  exact wirePart_rep k j

def physicalFields (w:WireRow):List Word:=
  [w.state,w.inputHead]++w.workHeads++w.workCells.map List.flatten++[w.outLength,w.outBits]

theorem physicalFields_length (k:Kind) (q n T:Nat) (w:WireRow) (h:(wireCodec k q n T).good w):
    (physicalFields w).length=4+2*tapes k:=by
  obtain ⟨_,_,hh,_,hc,_,_,_⟩:=(wireCodec_good k q n T w).mp h
  simp [physicalFields,hh,hc];omega

theorem physicalFields_flatten (k:Kind) (q n T:Nat) (w:WireRow) (h:(wireCodec k q n T).good w):
    (wireCodec k q n T).encode w=(physicalFields w).flatten:=by
  obtain ⟨_,_,hh,hhead,hc,hcells,_,_⟩:=(wireCodec_good k q n T w).mp h
  have hs:(listCodec (bitsCodec (T+1)) (tapes k)).encode w.workHeads=w.workHeads.flatten:=by
    rw [list_concat _ _ _ hh];simp [bitsCodec]
  have hcell (xs:List Word) (hm:xs∈w.workCells):(listCodec (bitsCodec 2) (T+1)).encode xs=xs.flatten:=by
    rw [list_concat _ _ _ (hcells _ hm).1];simp [bitsCodec]
  have hc':(listCodec (listCodec (bitsCodec 2) (T+1)) (tapes k)).encode w.workCells=
      (w.workCells.map List.flatten).flatten:=by
    rw [list_concat _ _ _ hc]
    congr 1
    apply List.map_congr_left
    exact hcell
  change w.state++(w.inputHead++((listCodec (bitsCodec (T+1)) (tapes k)).encode w.workHeads++
    ((listCodec (listCodec (bitsCodec 2) (T+1)) (tapes k)).encode w.workCells++
     (w.outLength++w.outBits))))=_
  simp [hs,hc',physicalFields,List.flatten_append,List.append_assoc]

theorem fields_lengths (k:Kind) (q:Nat) (F:Word) (T i:Nat) (raw:Word) (w:WireRow)
    (h:(wireCodec k q F.length T).good w):
    let x:=data q F T raw i
    (fieldSizes k).map (fun f=>(f x).length)=(physicalFields w).map List.length := by
  dsimp only
  let x:=data q F T raw i
  have h0:nth 0 x=List.replicate q true:=nth_encode _ _ (by simp)
  have h1:nth 1 x=F:=nth_encode _ _ (by simp)
  have h2:nth 2 x=List.replicate T true:=nth_encode _ _ (by simp)
  have hq:(qPlus x).length=q+2:=by simp [qPlus,h0]
  have hn:(nPlus x).length=F.length+2:=by simp [nPlus,h1]
  have ht:(tPlus x).length=T+1:=by simp [tPlus,h2]
  have htw:(twiceT x).length=2*(T+1):=by simp [twiceT,mulWord_len,ht]
  have ho:(outSize k x).length=outWidth k T:=by cases k <;> simp [outSize,outWidth,ht]
  obtain ⟨hs,hi,hh,hheads,hc,hcells,hol,hob⟩:=(wireCodec_good k q F.length T w).mp h
  have hheads':w.workHeads.map List.length=List.replicate (tapes k) (T+1):=by
    rw [←hh]
    have hmem:∀ a∈w.workHeads.map List.length,a=T+1:=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      exact hheads _ hz
    simpa only [List.length_map] using List.eq_replicate_of_mem hmem
  have hc':(w.workCells.map List.flatten).map List.length=List.replicate (tapes k) (2*(T+1)):=by
    rw [←hc]
    have hmem:∀ a∈(w.workCells.map List.flatten).map List.length,a=2*(T+1):=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hz
      obtain ⟨hxl,hxs2⟩:=hcells xs hxs
      have hs2:xs.map List.length=List.replicate xs.length 2:=by
        have hmem2:∀ n∈xs.map List.length,n=2:=by
          intro n hn
          obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hn
          exact hxs2 _ hu
        simpa only [List.length_map] using List.eq_replicate_of_mem hmem2
      simp [List.length_flatten,hs2,hxl,Nat.mul_comm]
    simpa only [List.length_map] using List.eq_replicate_of_mem hmem
  change (fieldSizes k).map (fun f=>(f x).length)=_
  simp [fieldSizes,physicalFields,List.map_append,List.map_replicate,hq,hn,ht,htw,ho,hs,hi,hol,hob,hheads',hc']

/-- Exact prefix slicing of any list of physically supplied blocks. -/
theorem flatten_slice (L:List Word) (j:Nat) (hj:j<L.length):
    ((L.flatten).drop ((L.take j).map List.length).sum).take (L[j]).length=L[j] :=by
  induction L generalizing j with
  | nil=>simp at hj
  | cons a L ih=>
    cases j with
    | zero=>simp
    | succ j=>
      have ht:j<L.length:=by simpa using hj
      simp only [List.flatten_cons,List.take_succ_cons,List.map_cons,List.sum_cons,List.getElem_cons_succ]
      rw [←List.drop_drop]
      simpa using ih j ht

#print axioms sumWord_rep
#print axioms sumWord_len
#print axioms fieldSizes_rep
#print axioms fieldLen_rep
#print axioms fieldOffset_rep
#print axioms wirePart_rep
#print axioms wireRecord_rep
#print axioms physicalFields_length
#print axioms physicalFields_flatten
#print axioms fields_lengths
#print axioms flatten_slice
end ATG.PaperII.PCMWireFields
