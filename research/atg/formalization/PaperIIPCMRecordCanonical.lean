import PaperIIPCMRecordCompose
import PaperIIPCMRecordTapeCells
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordCanonical
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordHeadStep PCMRecordTapeStep PCMRecordTapeCells PCMRecordCompose ConePack

def codeRecord (q:Nat) (r:Row):Word := encode (beBits (width q) r.dest::r.actions.map (beBits 2))
def fieldAt (q n T:Nat) (r:Row) (c d:Config) (j:Nat):Word :=
  match j with
  | 0=>beBits (width q) (q+1)
  | 1=>beBits (width q) d.state
  | 2=>codeRecord q r
  | 3=>oneHot (n+2) c.inputHead
  | 4=>oneHot (n+2) d.inputHead
  | 5=>c.output
  | 6=>d.output
  | j+7=>let i:=j/4
    match j%4 with
    | 0=>oneHot (T+1) (c.workHeads.getD i 0)
    | 1=>oneHot (T+1) (d.workHeads.getD i 0)
    | 2=>flatTrit (c.workCells.getD i [])
    | _=>flatTrit (d.workCells.getD i [])

def canonicalRecord (k:Kind) (q n T:Nat) (r:Row) (c d:Config):Word :=
  encode (List.ofFn (fun j:Fin (7+4*tapes k)=>fieldAt q n T r c d j.val))

theorem record_arity (k:Kind) (q n T:Nat) (r:Row) (c d:Config):
    arity (7+4*tapes k) (canonicalRecord k q n T r c d)=true := by
  apply (arity_encode_exact _ _).mpr
  simp

theorem record_nth (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (j:Nat) (hj:j<7+4*tapes k):
    nth j (canonicalRecord k q n T r c d)=fieldAt q n T r c d j := by
  unfold canonicalRecord
  rw [nth_encode _ _ (by simpa using hj),List.getElem_ofFn]

theorem dest_nth (q:Nat) (r:Row):nth 0 (codeRecord q r)=beBits (width q) r.dest :=
  nth_encode _ _ (by simp)

theorem action_nth (q:Nat) (r:Row) (a:Nat) (ha:a<r.actions.length):
    nth (a+1) (codeRecord q r)=beBits 2 (r.actions.getD a 0) := by
  unfold codeRecord
  rw [nth_encode _ _ (by simp;omega),List.getElem_cons_succ,List.getElem_map]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha]

theorem canonical_action (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (a:Nat)
    (ha:a<r.actions.length):
    selectedAction a (canonicalRecord k q n T r c d)=beBits 2 (r.actions.getD a 0) := by
  unfold selectedAction
  rw [record_nth _ _ _ _ _ _ _ _ (by omega)]
  exact action_nth _ _ _ ha

theorem field_hot_old (q n T:Nat) (r:Row) (c d:Config) (i:Nat):
    fieldAt q n T r c d (7+4*i)=oneHot (T+1) (c.workHeads.getD i 0) := by
  rw [show 7+4*i=4*i+7 by omega]
  simp [fieldAt]
theorem field_hot_new (q n T:Nat) (r:Row) (c d:Config) (i:Nat):
    fieldAt q n T r c d (8+4*i)=oneHot (T+1) (d.workHeads.getD i 0) := by
  rw [show 8+4*i=(4*i+1)+7 by omega]
  simp [fieldAt,show (4*i+1)/4=i by omega]
theorem field_cells_old (q n T:Nat) (r:Row) (c d:Config) (i:Nat):
    fieldAt q n T r c d (9+4*i)=flatTrit (c.workCells.getD i []) := by
  rw [show 9+4*i=(4*i+2)+7 by omega]
  simp [fieldAt,show (4*i+2)/4=i by omega]
theorem field_cells_new (q n T:Nat) (r:Row) (c d:Config) (i:Nat):
    fieldAt q n T r c d (10+4*i)=flatTrit (d.workCells.getD i []) := by
  rw [show 10+4*i=(4*i+3)+7 by omega]
  simp [fieldAt,show (4*i+3)/4=i by omega]

theorem input_record (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (ha:tapes k<r.actions.length):
    inputHeadRecord k (canonicalRecord k q n T r c d)=
      encode [oneHot (n+2) c.inputHead,oneHot (n+2) d.inputHead,beBits 2 (r.actions.getD (tapes k) 0)] := by
  unfold inputHeadRecord packFields
  simp only [List.map_cons,List.map_nil]
  rw [record_nth _ _ _ _ _ _ _ _ (by omega),record_nth _ _ _ _ _ _ _ _ (by omega),canonical_action _ _ _ _ _ _ _ _ ha]
  rfl

theorem output_record (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (ha:r.actions.length=fields k):
    outputRecord k (canonicalRecord k q n T r c d)=
      encode [c.output,d.output,beBits 2 (r.actions.getD (2*tapes k+1) 0)] := by
  unfold outputRecord packFields
  simp only [List.map_cons,List.map_nil]
  rw [record_nth _ _ _ _ _ _ _ _ (by omega),record_nth _ _ _ _ _ _ _ _ (by omega)]
  cases k
  · change encode [c.output,d.output,selectedAction (2*tapes .search+1) (canonicalRecord .search q n T r c d)]=_
    have hb:2*tapes .search+1<r.actions.length:=by rw [ha]; decide
    rw [canonical_action _ _ _ _ _ _ _ _ hb]
  · have h:(r.actions.getD (2*tapes .decision+1) 0)=0:=by
      have hb:r.actions.length≤2*tapes .decision+1:=by rw [ha];decide
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hb];rfl
    rw [h]
    rfl

theorem work_head_record (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (i:Nat)
    (hi:i<tapes k) (ha:tapes k+1+i<r.actions.length):
    workHeadRecord k i (canonicalRecord k q n T r c d)=
      encode [oneHot (T+1) (c.workHeads.getD i 0),oneHot (T+1) (d.workHeads.getD i 0),
        beBits 2 (r.actions.getD (tapes k+1+i) 0)] := by
  unfold workHeadRecord packFields
  simp only [List.map_cons,List.map_nil]
  rw [record_nth _ _ _ _ _ _ _ _ (by omega),record_nth _ _ _ _ _ _ _ _ (by omega),
    field_hot_old,field_hot_new,canonical_action _ _ _ _ _ _ _ _ ha]

theorem work_tape_record (k:Kind) (q n T:Nat) (r:Row) (c d:Config) (i:Nat)
    (hi:i<tapes k) (ha:i<r.actions.length):
    workTapeRecord i (canonicalRecord k q n T r c d)=
      encode [oneHot (T+1) (c.workHeads.getD i 0),flatTrit (c.workCells.getD i []),
        flatTrit (d.workCells.getD i []),beBits 2 (r.actions.getD i 0)] := by
  unfold workTapeRecord packFields
  simp only [List.map_cons,List.map_nil]
  rw [record_nth _ _ _ _ _ _ _ _ (by omega),record_nth _ _ _ _ _ _ _ _ (by omega),
    record_nth _ _ _ _ _ _ _ _ (by omega),field_hot_old,field_cells_old,field_cells_new,
    canonical_action _ _ _ _ _ _ _ _ ha]

theorem headStep_actual (clip:Bool) (N h j a:Nat) (hh:h<N) (hj:j<N) (ha:a<3):
    headStepCheck clip (encode [oneHot N h,oneHot N j,beBits 2 a])=true ↔
      j=(if clip then min (N-1) (moveHead h a) else moveHead h a) := by
  have ho:decodeHot (oneHot N h).length (oneHot N h)=some h:=by
    rw [oneHot_length];exact decodeHot_exact.mpr ⟨hh,rfl⟩
  have hn:decodeHot (oneHot N h).length (oneHot N j)=some j:=by
    rw [oneHot_length];exact decodeHot_exact.mpr ⟨hj,rfl⟩
  simpa [oneHot_length] using headStepCheck_exact_valid clip _ _ _ ho hn (decodeTrit_encode _ ha)

end ATG.PaperII.PCMRecordCanonical

#print axioms ATG.PaperII.PCMRecordCanonical.record_arity
#print axioms ATG.PaperII.PCMRecordCanonical.record_nth
#print axioms ATG.PaperII.PCMRecordCanonical.dest_nth
#print axioms ATG.PaperII.PCMRecordCanonical.action_nth
#print axioms ATG.PaperII.PCMRecordCanonical.canonical_action
#print axioms ATG.PaperII.PCMRecordCanonical.field_hot_old
#print axioms ATG.PaperII.PCMRecordCanonical.field_hot_new
#print axioms ATG.PaperII.PCMRecordCanonical.field_cells_old
#print axioms ATG.PaperII.PCMRecordCanonical.field_cells_new
#print axioms ATG.PaperII.PCMRecordCanonical.input_record
#print axioms ATG.PaperII.PCMRecordCanonical.output_record
#print axioms ATG.PaperII.PCMRecordCanonical.work_head_record
#print axioms ATG.PaperII.PCMRecordCanonical.work_tape_record
#print axioms ATG.PaperII.PCMRecordCanonical.headStep_actual
