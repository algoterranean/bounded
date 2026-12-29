import Std
namespace A2197
theorem share_reconstruct (w r : Bool) :
 Bool.xor r (Bool.xor r w) = w := by
 cases r <;> cases w <;> decide
theorem mask_translate_involutive (w r : Bool) :
 Bool.xor (Bool.xor r w) w = r := by
 cases r <;> cases w <;> decide
theorem hidden_projection_image {X Y : Type} (sample : X → Y)
 (translate : X → X) (h : ∀ x, translate (translate x) = x) :
 (∀ y, (∃ x, sample (translate x) = y) ↔ ∃ x, sample x = y) := by
 intro y
 constructor
 · intro e
   obtain ⟨x,hx⟩ := e
   exact ⟨translate x,hx⟩
 · intro e
   obtain ⟨x,hx⟩ := e
   exact ⟨translate x,by rw [h x]; exact hx⟩
theorem contextual_erase {X W : Type} (old : X → Prop)
 (full : X → W → Prop) (C : X → Prop)
 (extend : ∀ x, old x → ∃ w, full x w)
 (entail : ∀ x w, full x w → C x) : ∀ x, old x → C x := by
 intro x hx
 obtain ⟨w,hw⟩ := extend x hx
 exact entail x w hw
theorem local_unsafe_union {X Y : Type} (safe : X → Prop)
 (join : X → X → Y) (bad : Y → Prop) (x y : X)
 (sx : safe x) (sy : safe y) (hbad : bad (join x y)) :
 safe x ∧ safe y ∧ bad (join x y) := ⟨sx,sy,hbad⟩
theorem finite_support_omission {W : Type} (valid : W → Prop)
 (represented : Nat → W → Prop)
 (safe : ∀ n w, represented n w → ¬ valid w)
 (w : W) (hw : ∃ n, represented n w) : ¬ valid w := by
 obtain ⟨n,hn⟩ := hw
 exact safe n w hn
#print axioms share_reconstruct
#print axioms mask_translate_involutive
#print axioms hidden_projection_image
#print axioms contextual_erase
#print axioms local_unsafe_union
#print axioms finite_support_omission
end A2197
