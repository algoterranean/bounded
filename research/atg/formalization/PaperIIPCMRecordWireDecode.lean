import PaperIIPCMRecordWireContent
import PaperIIPCMRecordWireInverse
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordWireDecode
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordTritStream PCMRecordOutputShape
open PCMRecordWireShape PCMRecordWireContent PCMRecordWireInverse PCMRecordTransition PCMRecordTapeCells ConePack

theorem decodeList_some_iff {α β:Type} (f:α→Option β) (as:List α):
    (decodeList f as).isSome=true ↔ ∀ a∈as,(f a).isSome=true := by
  induction as with
  | nil=>simp [decodeList]
  | cons a as ih=>
    cases h:f a <;> cases ht:decodeList f as <;> simp [decodeList,h,ht] at ih ⊢ <;> simp_all

theorem decodeList_len {α β:Type} (f:α→Option β) (as:List α) (bs:List β)
    (h:decodeList f as=some bs):bs.length=as.length := by
  induction as generalizing bs with
  | nil=>simp [decodeList] at h;subst bs;rfl
  | cons a as ih=>
    cases hf:f a with
    | none=>simp [decodeList,hf] at h
    | some b=>
      cases ht:decodeList f as with
      | none=>simp [decodeList,hf,ht] at h
      | some ys=>
        have he:b::ys=bs:=by simpa [decodeList,hf,ht] using h
        subst bs
        simp [ih _ ht]

theorem decodeList_mem_values {α β:Type} (f:α→Option β) (P:β→Prop) (as:List α) (bs:List β)
    (h:decodeList f as=some bs) (hm:∀ a∈as,∀ b,f a=some b→P b):
    ∀ b∈bs,P b := by
  induction as generalizing bs with
  | nil=>simp [decodeList] at h;subst bs;simp
  | cons a as ih=>
    cases hf:f a with
    | none=>simp [decodeList,hf] at h
    | some b=>
      cases ht:decodeList f as with
      | none=>simp [decodeList,hf,ht] at h
      | some ys=>
        have he:b::ys=bs:=by simpa [decodeList,hf,ht] using h
        subst bs
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hm a (by simp) _ hf
        · exact ih _ ht (fun a ha=>hm a (List.mem_cons_of_mem _ ha)) _ hz

theorem content_decode_some (k:Kind) (q n T:Nat) (w:WireRow)
    (hG:(wireCodec k q n T).good w) (h:WireContent k q n T w):
    (decodeWire k q n T w).isSome=true := by
  obtain ⟨_,_,hH,_,hC,hW,_,_⟩:=(wireCodec_good _ _ _ _ _).mp hG
  obtain ⟨hS,hI,hTape,hO⟩:=h
  obtain ⟨s,hs⟩:=Option.isSome_iff_exists.mp hS
  obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp hI
  have hHs:(decodeList (decodeHot (T+1)) w.workHeads).isSome=true:=by
    apply (decodeList_some_iff _ _).mpr
    intro a ha
    obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp ha
    have hJ:j<tapes k:=by omega
    simpa only [getD_eq_getElem' _ _ _ hj] using (hTape j hJ).1
  obtain ⟨wh,hh⟩:=Option.isSome_iff_exists.mp hHs
  have hCs:(decodeList (decodeList decodeTrit) w.workCells).isSome=true:=by
    apply (decodeList_some_iff _ _).mpr
    intro a ha
    obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp ha
    have hJ:j<tapes k:=by omega
    apply (trits_flatten _ (hW _ (List.getElem_mem _)).2).mp
    simpa only [getD_eq_getElem' _ _ _ hj] using (hTape j hJ).2
  obtain ⟨wc,hw⟩:=Option.isSome_iff_exists.mp hCs
  have hwh:wh.length=tapes k:=(decodeList_len _ _ _ hh).trans hH
  have hwc:wc.length=tapes k:=(decodeList_len _ _ _ hw).trans hC
  have hwlen:∀ xs∈wc,xs.length=T+1:=by
    exact decodeList_mem_values (decodeList decodeTrit) (fun xs:List Nat=>xs.length=T+1) _ _ hw (fun a ha b hb=>
      (decodeList_len _ _ _ hb).trans (hW _ ha).1)
    /-
    intro a ha b hb
    exact (decodeList_len _ _ _ hb).trans (hW _ ha).1
    -/
  have hAll:wc.all (fun xs=>xs.length==T+1)=true:=List.all_eq_true.mpr (fun xs hx=>beq_iff_eq.mpr (hwlen _ hx))
  cases k
  · obtain ⟨l,hl,hB,hpad⟩:=hO
    have hPB:(w.outBits.length==T+1 && w.outBits==w.outBits.take l++List.replicate (T+1-l) false)=true:=
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hB,beq_iff_eq.mpr hpad⟩
    have hDim:(wh.length==tapes .search && wc.length==tapes .search &&
      wc.all (fun xs=>xs.length==T+1))=true:=by rw [hwh,hwc,hAll];rfl
    simp only [decodeWire,hs,hi,hh,hw,Bind.bind,Option.bind,hDim,Bool.not_true,if_false,if_pos rfl,hl,hPB,if_true]
    rfl
  · obtain ⟨hL,hB⟩:=hO
    have hDim:(wh.length==tapes .decision && wc.length==tapes .decision &&
      wc.all (fun xs=>xs.length==T+1))=true:=by rw [hwh,hwc,hAll];rfl
    simp [decodeWire,hs,hi,hh,hw,hwh,hwc,hAll,hL,hB]
    exact hwlen

theorem canonical_content (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c)
    (hO:c.output.length<T+1) :
    WireContent k q n T (encodeWire k q n T c) := by
  unfold WireContent
  have h1:decodeHot (q+2) (encodeWire k q n T c).state=some c.state:=
    decodeHot_exact.mpr ⟨by have :=hc.state;omega,rfl⟩
  have h2:decodeHot (n+2) (encodeWire k q n T c).inputHead=some c.inputHead:=
    decodeHot_exact.mpr ⟨hc.input,rfl⟩
  refine ⟨by rw [h1];rfl,by rw [h2];rfl,?_,?_⟩
  · intro j hj
    have hH:j<c.workHeads.length:=by rw [hc.headsLen];exact hj
    have hC:j<c.workCells.length:=by rw [hc.cellsLen];exact hj
    have heH:(encodeWire k q n T c).workHeads.getD j []=oneHot (T+1) (c.workHeads.getD j 0):=by
      simp [encodeWire,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hH]
    have heC:(encodeWire k q n T c).workCells.getD j []=(c.workCells.getD j []).map (beBits 2):=by
      simp [encodeWire,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hC]
    rw [heH,heC,decodeHot_exact.mpr ⟨hc.head _ hj,rfl⟩]
    refine ⟨rfl,?_⟩
    change tritsOK (flatTrit (c.workCells.getD j []))=true
    exact (tritsOK_exact _).mpr ⟨_,hc.trit _ hj,rfl⟩
  · cases k
    · change ∃ l,decodeHot (T+1) (oneHot (T+1) c.output.length)=some l ∧
        (c.output++List.replicate (T+1-c.output.length) false).length=T+1 ∧
        c.output++List.replicate (T+1-c.output.length) false=
          (c.output++List.replicate (T+1-c.output.length) false).take l++List.replicate (T+1-l) false
      exact ⟨c.output.length,decodeHot_exact.mpr ⟨hO,rfl⟩,by simp;omega,by simp⟩
    · exact ⟨rfl,rfl⟩

theorem rowShape_decodeSome (k:Kind) (q n T:Nat) (w:WireRow)
    (hG:(wireCodec k q n T).good w):
    rowShapeCheck k (rowInput q n T (wireRecord w))=true ↔ (decodeWire k q n T w).isSome=true := by
  rw [rowShape_content _ _ _ _ _ hG]
  constructor
  · exact content_decode_some _ _ _ _ _ hG
  · intro h
    obtain ⟨c,hc⟩:=Option.isSome_iff_exists.mp h
    obtain ⟨he,hs,hO,_⟩:=decodeWire_inverse _ _ _ _ _ _ hc
    rw [he]
    exact canonical_content _ _ _ _ _ hs hO

end ATG.PaperII.PCMRecordWireDecode

#print axioms ATG.PaperII.PCMRecordWireDecode.decodeList_some_iff
#print axioms ATG.PaperII.PCMRecordWireDecode.decodeList_len
#print axioms ATG.PaperII.PCMRecordWireDecode.decodeList_mem_values
#print axioms ATG.PaperII.PCMRecordWireDecode.content_decode_some
#print axioms ATG.PaperII.PCMRecordWireDecode.canonical_content
#print axioms ATG.PaperII.PCMRecordWireDecode.rowShape_decodeSome
