import Std
namespace ROOT1623

theorem missing_cell {I C W : Type}
    (Val : W → Prop) (cell : I → W → C) (present : C → Prop)
    (Accept : Prop)
    (complete : ∀ w, Val w → (∀ i, present (cell i w)) → Accept)
    (w : W) (valid : Val w) (no : ¬ Accept) :
    ∃ i, ¬ present (cell i w) := by
  classical
  apply Classical.byContradiction
  intro h
  have hAll : ∀ i, present (cell i w) := by
    intro i
    exact Classical.byContradiction (fun hn => h ⟨i, hn⟩)
  exact no (complete w valid hAll)

theorem positive_only_sound {I B W : Type} 
    (T : I → B → Bool) (Val : I → B → W → Prop) (get : I → B → W)
    (sound : ∀ i b, T i b = true → Val i b (get i b))
    (b : B) (rows : ∀ i, T i b = true) :
    ∀ i, Val i b (get i b) := fun i => sound i b (rows i)

theorem insert_new {C : Type} [DecidableEq C] (S : List C) (c : C)
    (fresh : c ∉ S) : (c :: S).Nodup ∧ (c :: S).length = S.length + 1
        ↔ S.Nodup := by
  simp [fresh]

theorem grows (used : Nat → Nat) (step : ∀ i, used (i+1) ≥ used i + 1)
    (i : Nat) : used i ≥ used 0 + i := by
  induction i with
  | zero => simp
  | succ i ih => have hs := step i; omega

theorem cannot_all_extend (used : Nat → Nat) (M : Nat)
    (bounded : ∀ i, used i ≤ M) :
    ¬ ∀ i, used (i+1) ≥ used i + 1 := by
  intro step
  have hg := grows used step (M+1)
  have hb := bounded (M+1)
  omega

#print axioms missing_cell
#print axioms positive_only_sound
#print axioms insert_new
#print axioms grows
#print axioms cannot_all_extend
end ROOT1623
