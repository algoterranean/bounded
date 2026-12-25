import PaperIIPCMRecordWireShape
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordWireContent
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordCodeRow PCMRecordHeadStep PCMRecordTapeStep
open PCMRecordCompose PCMRecordTritStream PCMRecordOutputShape PCMRecordWireShape ConePack

theorem row_hot_state (q n T:Nat) (w:WireRow):
    typedHot qWidth 0 (rowInput q n T (wireRecord w))=(decodeHot (q+2) w.state).isSome := by
  rw [typedHot,hotField_exact,qWidth_exact,inField_exact,wire_state]

theorem row_hot_input (q n T:Nat) (w:WireRow):
    typedHot nWidth 1 (rowInput q n T (wireRecord w))=(decodeHot (n+2) w.inputHead).isSome := by
  rw [typedHot,hotField_exact,nWidth_exact,inField_exact,wire_input]

theorem row_hot_head (k:Kind) (q n T:Nat) (w:WireRow) (i:Nat) (hi:i<tapes k) (hh:w.workHeads.length=tapes k):
    typedHot tWidth (2+i) (rowInput q n T (wireRecord w))=(decodeHot (T+1) (w.workHeads.getD i [])).isSome := by
  rw [typedHot,hotField_exact,tWidth_exact,List.length_replicate,inField_exact,wire_head _ _ _ hi hh]

theorem getD_member {α:Type} (xs:List α) (i:Nat) (d:α) (hi:i<xs.length):
    xs.getD i d∈xs := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.getElem_mem _

theorem flatten_width_two (xs:List Word) (h:∀ a∈xs,a.length=2):
    xs.flatten.length=2*xs.length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    rw [h a (by simp),ih (fun a ha=>h a (by simp [ha]))]
    omega

theorem row_work_check (k:Kind) (q n T:Nat) (w:WireRow) (i:Nat) (hi:i<tapes k)
    (hh:w.workHeads.length=tapes k) (hc:w.workCells.length=tapes k)
    (hw:∀ xs∈w.workCells,xs.length=T+1 ∧ ∀ a∈xs,a.length=2):
    tapeShape k i (rowInput q n T (wireRecord w))=true ↔
      (decodeHot (T+1) (w.workHeads.getD i [])).isSome=true ∧ tritsOK (w.workCells.getD i []).flatten=true := by
  unfold tapeShape
  rw [row_hot_head _ _ _ _ _ _ hi hh]
  simp only [Bool.and_eq_true,lengthW_exact,cellsWidth_exact,inField_exact,wire_cells _ _ _ hi hh hc]
  have hl: (w.workCells.getD i []).flatten.length=2*(T+1):=by
    have H:=hw (w.workCells.getD i []) (getD_member w.workCells i [] (by omega : i<w.workCells.length))
    rw [flatten_width_two _ H.2,H.1]
  rw [hl]
  simp only [and_true,true_and]

theorem wire_output_input (k:Kind) (q n T:Nat) (w:WireRow) (hh:w.workHeads.length=tapes k)
    (hc:w.workCells.length=tapes k):
    wireOutputInput k (rowInput q n T (wireRecord w))=
      pairRaw (List.replicate (T+1) true) (encode [w.outLength,w.outBits]) := by
  unfold wireOutputInput wireOutputRecord packFields
  simp only [List.map_cons,List.map_nil,tWidth_exact,inField_exact,wire_outLength _ _ hh hc,wire_outBits _ _ hh hc]

def OutputContent (k:Kind) (T:Nat) (w:WireRow):Prop :=
  if k=.search then ∃ l,decodeHot (T+1) w.outLength=some l ∧ w.outBits.length=T+1 ∧
      w.outBits=w.outBits.take l++List.replicate (T+1-l) false
  else w.outLength=[] ∧ w.outBits=[]

theorem row_output_check (k:Kind) (q n T:Nat) (w:WireRow) (hh:w.workHeads.length=tapes k)
    (hc:w.workCells.length=tapes k):
    rowOutputShape k (rowInput q n T (wireRecord w))=true ↔ OutputContent k T w := by
  cases k
  · change outputShape (wireOutputInput .search (rowInput q n T (wireRecord w)))=true ↔ _
    rw [wire_output_input _ _ _ _ _ hh hc,outputShape_exact,List.length_replicate]
    rfl
  · change (eqConst [] (inField (2+2*tapes .decision) (rowInput q n T (wireRecord w))) &&
        eqConst [] (inField (3+2*tapes .decision) (rowInput q n T (wireRecord w))))=true ↔ _
    rw [inField_exact,inField_exact,wire_outLength _ _ hh hc,wire_outBits _ _ hh hc]
    simp [eqConst,OutputContent]

def WireContent (k:Kind) (q n T:Nat) (w:WireRow):Prop :=
  (decodeHot (q+2) w.state).isSome=true ∧ (decodeHot (n+2) w.inputHead).isSome=true ∧
  (∀ i<tapes k,(decodeHot (T+1) (w.workHeads.getD i [])).isSome=true ∧ tritsOK (w.workCells.getD i []).flatten=true) ∧
  OutputContent k T w

/-- Under actual fixed-length flat codec geometry, this native row
validator checks every physical one-hot, trit, and padded output field.
There is no hidden row or cell-level validation hypothesis. -/
theorem rowShape_content (k:Kind) (q n T:Nat) (w:WireRow) (h:(wireCodec k q n T).good w):
    rowShapeCheck k (rowInput q n T (wireRecord w))=true ↔ WireContent k q n T w := by
  obtain ⟨_,_,hh,_,hc,hw,_,_⟩:=(wireCodec_good _ _ _ _ _).mp h
  have ha:arity (4+2*tapes k) (wireRecord w)=true:=(arity_encode_exact _ _).mpr (wireFields_length _ _ hh hc)
  unfold rowShapeCheck WireContent
  rw [rowInput_arity,rowInput_record,ha,row_hot_state,row_hot_input]
  simp only [Bool.and_eq_true,true_and,allChecks_exact,List.mem_map,List.mem_range]
  have hW:(∀ f, (∃ i, i<tapes k ∧ tapeShape k i=f)→f (rowInput q n T (wireRecord w))=true) ↔
      ∀ i<tapes k,(decodeHot (T+1) (w.workHeads.getD i [])).isSome=true ∧ tritsOK (w.workCells.getD i []).flatten=true := by
    constructor
    · intro h i hi
      exact (row_work_check _ _ _ _ _ i hi hh hc hw).mp (h _ ⟨i,hi,rfl⟩)
    · intro h f hf
      obtain ⟨i,hi,rfl⟩:=hf
      exact (row_work_check _ _ _ _ _ i hi hh hc hw).mpr (h i hi)
  rw [hW,row_output_check _ _ _ _ _ hh hc]
  tauto

theorem trits_flatten (xs:List Word) (h:∀ a∈xs,a.length=2):
    tritsOK xs.flatten=true ↔ (decodeList decodeTrit xs).isSome=true := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have ha:=h a (by simp)
    have ht:=ih (fun a ha=>h a (by simp [ha]))
    cases a with
    | nil=>simp at ha
    | cons b a=>
      cases a with
      | nil=>simp at ha
      | cons c a=>
        have hempty:a=[]:=by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at ha
          omega
        subst a
        cases he:decodeList decodeTrit xs <;> cases b <;> cases c <;>
          simp [tritsOK,badFlags,flag,next,decodeList,decodeTrit,beValue,bitNat,he] at ht ⊢ <;> assumption

end ATG.PaperII.PCMRecordWireContent

#print axioms ATG.PaperII.PCMRecordWireContent.row_hot_state
#print axioms ATG.PaperII.PCMRecordWireContent.row_hot_input
#print axioms ATG.PaperII.PCMRecordWireContent.row_hot_head
#print axioms ATG.PaperII.PCMRecordWireContent.getD_member
#print axioms ATG.PaperII.PCMRecordWireContent.flatten_width_two
#print axioms ATG.PaperII.PCMRecordWireContent.row_work_check
#print axioms ATG.PaperII.PCMRecordWireContent.wire_output_input
#print axioms ATG.PaperII.PCMRecordWireContent.row_output_check
#print axioms ATG.PaperII.PCMRecordWireContent.rowShape_content
#print axioms ATG.PaperII.PCMRecordWireContent.trits_flatten
