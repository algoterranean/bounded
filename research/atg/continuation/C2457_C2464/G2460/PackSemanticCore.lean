import RowsSemantic
import RuntimeResources

namespace ATG.PaperII.BatchRegion2460
open BatchModel
open BatchRuntime2443 (rowDecode rowEncode packDecode packEncode parseRows parseRowsRoundtrip packRoundtrip
  rowDecode_sound packDecode_sound parseRows_sound defaultPack)
open PCMRecordFields
open PaperI.Native
open ConePack
set_option maxHeartbeats 1800000

def rowBit (w : Word) : Bool := nth 1 w == [true]
def rowValid (w : Word) : Bool := arity 3 w && (rowBit w || nth 1 w == [false])

theorem rowValid_exact (w : Word) :
    rowValid w = true ↔ (rowDecode w).isSome = true := by
  constructor
  · intro h
    unfold rowValid at h
    obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨L,hl,he⟩:=(arity_exact 3 w).mp ha
    cases L with
    | nil => simp at hl
    | cons F L =>
      cases L with
      | nil => simp at hl
      | cons v L =>
        cases L with
        | nil => simp at hl
        | cons a L =>
          have hL : L=[] := by simpa using hl
          subst L
          have h1 : nth 1 w=v := by rw [←he,nth_encode _ _ (by simp)]; rfl
          unfold rowBit at hb
          rw [h1] at hb
          rcases Bool.or_eq_true_iff.mp hb with h|h
          · have hv:=beq_iff_eq.mp h
            rw [hv] at he
            rw [←he]
            simp [rowDecode,decode_complete,Bind.bind,Option.bind]
          · have hv:=beq_iff_eq.mp h
            rw [hv] at he
            rw [←he]
            simp [rowDecode,decode_complete,Bind.bind,Option.bind]
  · intro h
    obtain ⟨r,hr⟩:=Option.isSome_iff_exists.mp h
    rw [←rowDecode_sound _ _ hr]
    obtain ⟨F,b,a⟩:=r
    unfold rowEncode rowValid rowBit
    have ha : arity 3 (encode [F,[b],a]) = true :=
      (arity_exact _ _).mpr ⟨_,rfl,rfl⟩
    rw [ha,nth_encode _ _ (by simp)]
    cases b <;> rfl

theorem parseRowsSome (ws : List Word) :
    (parseRows ws).isSome = true ↔ ∀ w ∈ ws, rowValid w = true := by
  induction ws with
  | nil => simp [parseRows]
  | cons w ws ih =>
    cases h : rowDecode w with
    | none =>
      have hw : rowValid w = false := by
        apply Bool.eq_false_of_not_eq_true
        rw [rowValid_exact,h]
        simp
      simp [parseRows,h,Bind.bind,Option.bind,hw]
    | some r =>
      have hw : rowValid w = true := by rw [rowValid_exact,h]; rfl
      cases ht : parseRows ws with
      | none => simp [ht,parseRows,h,Bind.bind,Option.bind,hw] at ih ⊢ <;> exact ih
      | some rs => simp [ht,parseRows,h,Bind.bind,Option.bind,hw] at ih ⊢ <;> exact ih

theorem packValid_exact (rowsAll : (Word→Bool)→Word→Bool)
    (rowsAll_exact : ∀ (p : Word→Bool) (ls : List Word) (receipt : Word),
      rowsAll p (encode [encode ls,receipt])=true ↔ ∀ r ∈ ls,p r=true)
    (w : Word) :
    (arity 2 w && (decode (nth 0 w)).isSome && rowsAll rowValid w) = true ↔ (packDecode w).isSome = true := by
  constructor
  · intro h
    obtain ⟨hab,hc⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hab
    obtain ⟨L,hl,he⟩:=(arity_exact _ _).mp ha
    cases L with
    | nil => simp at hl
    | cons body L =>
      cases L with
      | nil => simp at hl
      | cons receipt tail =>
        have ht : tail=[] := by simpa using hl
        subst tail
        have hn : nth 0 w=body := by rw [←he,nth_encode _ _ (by simp)];rfl
        rw [hn] at hb
        obtain ⟨ws,hws⟩:=Option.isSome_iff_exists.mp hb
        rw [←decode_sound _ _ hws] at he
        rw [←he] at hc
        have hrows := (rowsAll_exact _ _ _).mp hc
        rw [←parseRowsSome] at hrows
        obtain ⟨rs,hrs⟩:=Option.isSome_iff_exists.mp hrows
        rw [←he]
        simp [packDecode,decode_complete,hrs,Bind.bind,Option.bind]
  · intro h
    obtain ⟨p,hp⟩:=Option.isSome_iff_exists.mp h
    rw [←packDecode_sound _ _ hp]
    unfold packEncode
    have ha : arity 2 (encode [encode (p.rows.map rowEncode),p.receipt]) = true :=
      (arity_exact _ _).mpr ⟨_,rfl,rfl⟩
    have hc : rowsAll rowValid (encode [encode (p.rows.map rowEncode),p.receipt]) = true := by
      apply (rowsAll_exact _ _ _).mpr
      rw [←parseRowsSome,parseRowsRoundtrip]
      rfl
    rw [ha,nth_encode _ _ (by simp),hc]
    change (true && (decode (encode (p.rows.map rowEncode))).isSome && true)=true
    rw [decode_complete]
    rfl

#print axioms packValid_exact
#print axioms rowValid_exact
#print axioms parseRowsSome
end ATG.PaperII.BatchRegion2460
