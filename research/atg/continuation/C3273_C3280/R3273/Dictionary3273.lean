import Std
namespace ATG.Dictionary3273

theorem fresh_add {K : Type} (D : List K) (k : K) (hn : D.Nodup)
    (fresh : k ∉ D) : (k :: D).Nodup ∧ (k :: D).length = D.length+1 := by
  exact ⟨List.nodup_cons.mpr ⟨fresh,hn⟩,rfl⟩

theorem cardinal_progress (f : Nat → Nat) (s B : Nat)
    (h : ∀ i, i < s → f (i+1)=f i+1) (hc : f s ≤ B) :
    s+f 0 ≤ B := by
  have h' : ∀ j, j ≤ s → f j=j+f 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := h j (by omega)
      omega
  have hlast := h' s (Nat.le_refl _)
  omega

theorem positive_class_progress {F K W V : Type}
    (Key : F → K) (Original : F → W → Prop) (Rep : K → V → Prop)
    (up : ∀ f w, Original f w → ∃ v, Rep (Key f) v)
    (D : List K) (f : F) (w : W)
    (no_ : Key f ∉ D) (hv : Original f w) (hn : D.Nodup) :
    ∃ v, Rep (Key f) v ∧ (Key f :: D).Nodup ∧ (Key f :: D).length=D.length+1 := by
  obtain ⟨v,hv'⟩ := up f w hv
  obtain ⟨h1,h2⟩ := fresh_add D (Key f) hn no_
  exact ⟨v,hv',h1,h2⟩

theorem final_mask_correct {F W : Type} (Val : F → W → Prop)
    (mark : F → Prop)
    (positive : ∀ f, mark f → ∃ w, Val f w)
    (negative : ∀ f, ¬mark f → ∀ w, ¬Val f w) :
    ∀ f, mark f ↔ ∃ w, Val f w := by
  intro f
  constructor
  · exact positive f
  · rintro ⟨w,hw⟩
    apply Classical.byContradiction
    intro h
    exact negative f h w hw

theorem tentative_slots (pass B pos r : Nat) (hp : pass ≤ B) (hi : pos < r) :
    pass*r+pos < (B+1)*r := by
  have h := Nat.mul_le_mul_right r hp
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms fresh_add
#print axioms cardinal_progress
#print axioms positive_class_progress
#print axioms final_mask_correct
#print axioms tentative_slots
end ATG.Dictionary3273
