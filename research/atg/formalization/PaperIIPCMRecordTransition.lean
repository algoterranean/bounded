import PaperIIPCMRecordCanonical
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordTransition
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordHeadStep PCMRecordTapeStep PCMRecordTapeCells PCMRecordCompose PCMRecordCanonical ConePack

/-- Standard literal geometry of both supplied decoded rows, independent
of transition correctness. This is a local interface, not a substitute
for the arbitrary flat-row parser. -/
structure LocalShape (k:Kind) (q n T:Nat) (c:Config):Prop where
  state : c.state≤q+1
  input : c.inputHead<n+2
  headsLen : c.workHeads.length=tapes k
  cellsLen : c.workCells.length=tapes k
  head : ∀ i<tapes k,c.workHeads.getD i 0<T+1
  cells : ∀ i<tapes k,(c.workCells.getD i []).length=T+1
  trit : ∀ i<tapes k,∀ a∈c.workCells.getD i [],a<3

theorem act_getD (r:Row) (i a b:Nat) (hi:i<r.actions.length):
    r.actions.getD i a=r.actions.getD i b := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem act_bound (k:Kind) (q:Nat) (r:Row) (hr:rowOK k q r=true) (i:Nat):
    r.actions.getD i 0<3 := by
  by_cases hi:i<r.actions.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact (rowOK_iff _ _ _).mp hr |>.2.2 _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    decide

theorem canonical_code_good (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (hr:rowOK k q r=true):
    codeRowCheck k (pairRaw (nth 0 (canonicalRecord k q n T r c d))
      (nth 2 (canonicalRecord k q n T r c d)))=true := by
  obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp hr
  rw [record_nth _ _ _ _ _ _ _ _ (by omega),record_nth _ _ _ _ _ _ _ _ (by omega)]
  change codeRowCheck k (pairRaw (beBits (width q) (q+1))
    (encode (beBits (width q) r.dest::r.actions.map (beBits 2))))=true
  apply (codeRowCheck_native_rank _ _ _ _).mpr
  refine ⟨beBits_length _ _,by simpa using hl,?_,?_⟩
  · intro a hm
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp hm
    exact beBits_length _ _
  · have he:(r.actions.map (beBits 2)).map beValue=r.actions:=by
      rw [List.map_map]
      have hh:∀ xs:List Nat,(∀ a∈xs,a<3)→xs.map (beValue ∘ beBits 2)=xs:=by
        intro xs hx
        induction xs with
        | nil=>rfl
        | cons a as ih=>
          have hav:=hx a (by simp)
          simp only [List.map_cons,Function.comp_apply]
          rw [beBits_value _ _ (by omega),ih (fun b hb=>hx b (by simp [hb]))]
      exact hh _ ha
    rw [beBits_value _ _ (by have :=width_bound q;omega),he]
    exact hr

theorem canonical_dest_correct (k:Kind) (q n T:Nat) (r:Row) (c d:Config)
    (hr:rowOK k q r=true) (hd:d.state≤q+1) :
    nth 1 (canonicalRecord k q n T r c d)=nth 0 (nth 2 (canonicalRecord k q n T r c d)) ↔
      d.state=r.dest := by
  rw [record_nth _ _ _ _ _ _ _ _ (by omega),record_nth _ _ _ _ _ _ _ _ (by omega)]
  change beBits (width q) d.state=nth 0 (codeRecord q r) ↔ _
  rw [dest_nth]
  constructor
  · intro he
    have h:=congrArg beValue he
    have hb:=width_bound q
    have hv: r.dest≤q+1:=(rowOK_iff _ _ _).mp hr |>.1
    simpa [beBits_value _ _ (by omega : d.state<2^width q),
      beBits_value _ _ (by omega : r.dest<2^width q)] using h
  · intro he;rw [he]

theorem canonical_input_correct (k:Kind) (q T:Nat) (F:Word) (r:Row) (c d:Config)
    (hr:rowOK k q r=true) (hc:LocalShape k q F.length T c) (hd:LocalShape k q F.length T d):
    headStepCheck true (inputHeadRecord k (canonicalRecord k q F.length T r c d))=true ↔
      d.inputHead=moveInput F.length c.inputHead (r.actions.getD (tapes k) 1) := by
  have hl:r.actions.length=fields k:=(rowOK_iff _ _ _).mp hr |>.2.1
  have ha:tapes k<r.actions.length:=by cases k <;> simp [tapes,fields,hl]
  rw [input_record _ _ _ _ _ _ _ ha,headStep_actual _ _ _ _ _ hc.input hd.input (act_bound _ _ _ hr _)]
  rw [act_getD _ _ 0 1 ha]
  simp [moveInput]

theorem canonical_output_correct (k:Kind) (q n T:Nat) (r:Row) (c d:Config)
    (hr:rowOK k q r=true):
    outputCheck k (outputRecord k (canonicalRecord k q n T r c d))=true ↔
      d.output=c.output++appendAction k (r.actions.getD (2*tapes k+1) 0) := by
  rw [output_record _ _ _ _ _ _ _ ((rowOK_iff _ _ _).mp hr).2.1]
  exact outputCheck_exact _ _ _ _ (act_bound _ _ _ hr _)

theorem canonical_work_correct (k:Kind) (q n T:Nat) (r:Row) (c d:Config)
    (hr:rowOK k q r=true) (hc:LocalShape k q n T c) (hd:LocalShape k q n T d) (i:Nat) (hi:i<tapes k):
    (headStepCheck false (workHeadRecord k i (canonicalRecord k q n T r c d))=true ∧
       tapeStepCheck (workTapeRecord i (canonicalRecord k q n T r c d))=true) ↔
    d.workHeads.getD i 0=moveHead (c.workHeads.getD i 0) (r.actions.getD (tapes k+1+i) 1) ∧
      d.workCells.getD i []=(c.workCells.getD i []).set (c.workHeads.getD i 0) (r.actions.getD i 0) := by
  have hl:r.actions.length=fields k:=(rowOK_iff _ _ _).mp hr |>.2.1
  have ha:tapes k+1+i<r.actions.length:=by cases k <;> simp [tapes,fields,hl] at hi ⊢ <;> omega
  have hb:i<r.actions.length:=by omega
  rw [work_head_record _ _ _ _ _ _ _ _ hi ha,work_tape_record _ _ _ _ _ _ _ _ hi hb,
      headStep_actual _ _ _ _ _ (hc.head _ hi) (hd.head _ hi) (act_bound _ _ _ hr _)]
  have ht:=tapeStep_actual_cells (c.workCells.getD i []) (d.workCells.getD i []) (c.workHeads.getD i 0)
    (r.actions.getD i 0) (hc.trit _ hi) (hd.trit _ hi) ((hc.cells _ hi).trans (hd.cells _ hi).symm)
    (by rw [hc.cells _ hi];exact hc.head _ hi) (act_bound _ _ _ hr _)
  rw [hc.cells _ hi] at ht
  rw [ht,act_getD _ _ 0 1 ha]
  rfl

theorem getD_eq_getElem' {α:Type} (xs:List α) (i:Nat) (a:α) (hi:i<xs.length):
    xs.getD i a=xs[i] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem workHeads_eq (k:Kind) (r:Row) (c d:Config) (hl:d.workHeads.length=tapes k) :
    (∀ i<tapes k,d.workHeads.getD i 0=moveHead (c.workHeads.getD i 0) (r.actions.getD (tapes k+1+i) 1)) ↔
    d.workHeads=(List.range (tapes k)).map (fun i=>moveHead (c.workHeads.getD i 0) (r.actions.getD (tapes k+1+i) 1)) := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp [hl]
    · intro i ha hb
      have hi:i<tapes k:=by omega
      rw [List.getElem_map,List.getElem_range]
      have hh:=h i hi
      rw [getD_eq_getElem' _ _ _ ha] at hh
      exact hh
  · intro h i hi
    rw [h]
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

theorem workCells_eq (k:Kind) (r:Row) (c d:Config) (hl:d.workCells.length=tapes k) :
    (∀ i<tapes k,d.workCells.getD i []=(c.workCells.getD i []).set (c.workHeads.getD i 0) (r.actions.getD i 0)) ↔
    d.workCells=(List.range (tapes k)).map (fun i=>(c.workCells.getD i []).set (c.workHeads.getD i 0) (r.actions.getD i 0)) := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp [hl]
    · intro i ha hb
      have hi:i<tapes k:=by omega
      rw [List.getElem_map,List.getElem_range]
      have hh:=h i hi
      rw [getD_eq_getElem' _ _ _ ha] at hh
      exact hh
  · intro h i hi
    rw [h]
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

/-- For actual bounded decoded before/after configurations and any
valid selected code row, this native local check is exactly applyRow.
No transition equality is among the assumptions. The global selected
row lookup and frozen-vs-live branch must still be checked. -/
theorem selectedStep_applyRow (k:Kind) (q T:Nat) (F:Word) (r:Row) (c d:Config)
    (hr:rowOK k q r=true) (hc:LocalShape k q F.length T c) (hd:LocalShape k q F.length T d):
    selectedStepCheck k (canonicalRecord k q F.length T r c d)=true ↔ d=applyRow k F c r := by
  rw [selectedStepCheck_exact,record_arity,canonical_code_good _ _ _ _ _ _ _ hr,
      canonical_dest_correct _ _ _ _ _ _ _ hr hd.state,
      canonical_input_correct _ _ _ _ _ _ _ hr hc hd,canonical_output_correct _ _ _ _ _ _ _ hr]
  simp only [true_and]
  have he:(∀ i<tapes k,headStepCheck false (workHeadRecord k i (canonicalRecord k q F.length T r c d))=true ∧
      tapeStepCheck (workTapeRecord i (canonicalRecord k q F.length T r c d))=true) ↔
      (∀ i<tapes k,d.workHeads.getD i 0=moveHead (c.workHeads.getD i 0) (r.actions.getD (tapes k+1+i) 1)) ∧
      (∀ i<tapes k,d.workCells.getD i []=(c.workCells.getD i []).set (c.workHeads.getD i 0) (r.actions.getD i 0)) := by
    constructor
    · intro h
      exact ⟨fun i hi=>((canonical_work_correct _ _ _ _ _ _ _ hr hc hd i hi).mp (h i hi)).1,
        fun i hi=>((canonical_work_correct _ _ _ _ _ _ _ hr hc hd i hi).mp (h i hi)).2⟩
    · rintro ⟨h1,h2⟩ i hi
      exact (canonical_work_correct _ _ _ _ _ _ _ hr hc hd i hi).mpr ⟨h1 i hi,h2 i hi⟩
  rw [he,workHeads_eq _ _ _ _ hd.headsLen,workCells_eq _ _ _ _ hd.cellsLen]
  cases d
  simp only [applyRow,Config.mk.injEq]
  exact ⟨fun ⟨a,b,e,c,d⟩=>⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩=>⟨a,b,e,c,d⟩⟩

end ATG.PaperII.PCMRecordTransition

#print axioms ATG.PaperII.PCMRecordTransition.act_getD
#print axioms ATG.PaperII.PCMRecordTransition.act_bound
#print axioms ATG.PaperII.PCMRecordTransition.canonical_code_good
#print axioms ATG.PaperII.PCMRecordTransition.canonical_dest_correct
#print axioms ATG.PaperII.PCMRecordTransition.canonical_input_correct
#print axioms ATG.PaperII.PCMRecordTransition.canonical_output_correct
#print axioms ATG.PaperII.PCMRecordTransition.canonical_work_correct
#print axioms ATG.PaperII.PCMRecordTransition.getD_eq_getElem'
#print axioms ATG.PaperII.PCMRecordTransition.workHeads_eq
#print axioms ATG.PaperII.PCMRecordTransition.workCells_eq
#print axioms ATG.PaperII.PCMRecordTransition.selectedStep_applyRow
