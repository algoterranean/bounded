import Std

theorem finite_palette_merge {F W : Type} (Val : F → W → Prop)
    (g : Nat → F → W) (merge : F → W) (C : Nat → Prop)
    (correct : ∀ i f w, C i → Val f w → Val f (g i f))
    (select : ∀ f, (∃ i, Val f (g i f)) → Val f (merge f))
    (someCode : ∃ i, C i) :
    ∀ f w, Val f w → Val f (merge f) := by
  intro f w h
  obtain ⟨i,hi⟩ := someCode
  exact select f ⟨i,correct i f w hi h⟩

theorem rank_bound (q width B : Nat) (hw : 1≤width)
    (h : (q+2)*width≤B) : q+2≤B := by
  calc
    q+2 = (q+2)*1 := by simp
    _ ≤ (q+2)*width := Nat.mul_le_mul_left _ hw
    _ ≤ B := h

theorem yes_branch (yes left right : Prop)
    (localCheck : yes → left ∨ right) (h : yes) (noLeft : ¬left) : right := by
  cases localCheck h with
  | inl hl => exact False.elim (noLeft hl)
  | inr hr => exact hr

#print axioms finite_palette_merge
#print axioms rank_bound
#print axioms yes_branch
