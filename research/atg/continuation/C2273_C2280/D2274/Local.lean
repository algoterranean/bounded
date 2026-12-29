import Std
namespace D2274
-- The new decoder knows row-state affine fiber and local E point only.
-- On a chosen slice compatible with old B, the old B constraint is
-- redundant; exact entire fiber and good subset agree.
theorem erase_column_on_slice {W Y Z : Type}
    (row : W→Prop) (E : W→Y) (B : Y→Z) (b : Z)
    (y : Y) (hb : B y=b) (w : W) :
    (row w ∧ B (E w)=b ∧ E w=y) ↔ (row w ∧ E w=y) := by
  constructor
  · rintro ⟨hr,_,he⟩; exact ⟨hr,he⟩
  · rintro ⟨hr,he⟩
    exact ⟨hr,he ▸ hb,he⟩

theorem erase_column_good {W Y Z : Type}
    (row good : W→Prop) (E : W→Y) (B : Y→Z) (b : Z)
    (y : Y) (hb : B y=b) (w : W) :
    ((row w ∧ B (E w)=b ∧ E w=y) ∧ good w) ↔
    ((row w ∧ E w=y) ∧ good w) :=
  and_congr (erase_column_on_slice row E B b y hb w) Iff.rfl

-- A local point with a genuine old valid completion is in the
-- publicly enumerable row-state image, regardless of old column.
theorem local_image_capture {W Y Z : Type} (row : W→Prop)
    (E : W→Y) (B : Y→Z) (b : Z) (points : List Y)
    (cover : ∀ w,row w→E w∈points)
    (w : W) (hw : row w ∧ B (E w)=b) :
    ∃ y∈points, row w ∧ E w=y := by
  exact ⟨E w,cover w hw.1,hw.1,rfl⟩

-- Actual row-only exact clause/syndrome state is sufficient for merge.
-- The chosen E points (and any old B labels) need not agree globally.
theorem column_free_merge {I W O G : Type}
    (State : I→W→Prop) (Good : I→W→Prop)
    (oldColumn : I→O→W→Prop) (merge : (I→W)→G) (Val : G→Prop)
    (old : ∀ i,∃ o w,State i w ∧ Good i w ∧ oldColumn i o w)
    (assembly : ∀ w,(∀ i,State i (w i) ∧ Good i (w i))→Val (merge w)) :
    ∃ w : I→W,Val (merge w) := by
  classical
  have h : ∀ i,∃ w,State i w ∧ Good i w := by
    intro i
    obtain ⟨_,w,h1,h2,_⟩ := old i
    exact ⟨w,h1,h2⟩
  let w : I→W := fun i=>Classical.choose (h i)
  exact ⟨w,assembly w (fun i=>Classical.choose_spec (h i))⟩

theorem local_budget (j k a h h' : Nat) (h1:j+k≤h) (h2:a≤h') :
    (2^j*2^k)*2^a≤2^(h+h') := by
  calc
    (2^j*2^k)*2^a=2^(j+k)*2^a := by rw [Nat.pow_add]
    _≤2^h*2^h' := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h1)
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h2)
    _=2^(h+h') := (Nat.pow_add 2 h h').symm

theorem final_check_sound {F W : Type} (Val : F→W→Prop)
    (f : F) (w : W) (hw:Val f w) : ∃ u,Val f u := ⟨w,hw⟩

-- A satisfiable row may have no output satisfying the historical B;
-- this is not required when repairing ordinary raw Val.
theorem valid_without_old_column {W : Type} (Val Old : W→Prop)
    (old new : W) (hold : Val old ∧ Old old) (hnew : Val new) :
    (∃ w,Val w) ∧ (∃ w,Val w ∧ Old w) :=
  ⟨⟨new,hnew⟩,⟨old,hold⟩⟩

#print axioms erase_column_on_slice
#print axioms erase_column_good
#print axioms local_image_capture
#print axioms column_free_merge
#print axioms local_budget
#print axioms final_check_sound
#print axioms valid_without_old_column
end D2274
