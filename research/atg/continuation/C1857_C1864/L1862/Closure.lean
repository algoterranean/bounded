import Std

namespace L1862
-- Any selected row either remains allowed or projects to a signed/absolute blocker.
theorem cut_projects {I : Type} (sel blocked : I → Prop)
    (contr : (∀ i, sel i → ¬blocked i) → False) :
    ∃ i, sel i ∧ blocked i := by
  classical
  by_cases h : ∃ i, sel i ∧ blocked i
  · exact h
  · exact False.elim (contr (fun i hs hb => h ⟨i,hs,hb⟩))

-- Transport via two actual maps preserves genuine witnesshood.
theorem transport_compose {A B C : Type} (VA : A → Prop) (VB : B → Prop) (VC : C → Prop)
    (f : A → B) (g : B → C) (hf : ∀ x, VA x → VB (f x))
    (hg : ∀ y, VB y → VC (g y)) (x : A) (h : VA x) : VC (g (f x)) := hg _ (hf _ h)

-- Blocking more rows cannot make a monotone receipt true if already false.
theorem monotone_cut {Mask : Type} (le : Mask → Mask → Prop) (C : Mask → Bool)
    (mono : ∀ a b, le a b → C a = true → C b = true) (a b : Mask)
    (h : le a b) (hb : C b = false) : C a = false := by
  cases ha : C a
  · rfl
  · have := (mono a b h ha).symm.trans hb
    contradiction

-- Positive closure progression: each newly attained root uses one remaining fuel.
theorem fuel (v p : Nat) (h : p < v) : v-(p+1) < v-p := by omega

-- First-aware retained values preserve observations of old valid modes.
theorem old_mode {Q W : Type} (ValidOld ValidNew : W → Prop) (ObsOld ObsNew : W → Q)
    (keep : ∀ w, ValidOld w → ValidNew w ∧ ObsNew w = ObsOld w)
    (q : Q) (h : ∃ w, ValidOld w ∧ ObsOld w = q) :
    ∃ w, ValidNew w ∧ ObsNew w = q := by
  rcases h with ⟨w,hw,hq⟩
  rcases keep w hw with ⟨hn,he⟩
  exact ⟨w,hn,he.trans hq⟩

#print axioms cut_projects
#print axioms transport_compose
#print axioms monotone_cut
#print axioms fuel
#print axioms old_mode
end L1862
