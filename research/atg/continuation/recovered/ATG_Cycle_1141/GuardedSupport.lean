import Std
namespace Cycle1141

variable {X W : Type}

/-- A KPT candidate may only need the earlier challenges when their
    alleged witnesses are valid. This is just a finite bounded guard. -/
noncomputable def guarded (sat : X → W → Prop) (orig : Nat → (Nat → X) → (Nat → W) → W)
    (d : W) (i : Nat) (xs : Nat → X) (ys : Nat → W) : W := by
  classical
  exact if (∀ j, j < i → sat (xs j) (ys j)) then orig i xs ys else d

theorem guarded_eq_if_valid (sat : X → W → Prop) (orig : Nat → (Nat → X) → (Nat → W) → W)
    (d : W) (i : Nat) (xs : Nat → X) (ys : Nat → W)
    (h : ∀ j, j < i → sat (xs j) (ys j)) :
    guarded sat orig d i xs ys = orig i xs ys := by
  classical
  unfold guarded
  exact if_pos h

theorem guarded_eq_if_invalid (sat : X → W → Prop) (orig : Nat → (Nat → X) → (Nat → W) → W)
    (d : W) (i : Nat) (xs : Nat → X) (ys : Nat → W)
    (j : Nat) (hj : j < i) (h : ¬ sat (xs j) (ys j)) :
    guarded sat orig d i xs ys = d := by
  unfold guarded
  have hg : ¬ (∀ k, k < i → sat (xs k) (ys k)) := fun g => h (g j hj)
  simp [hg]

theorem guarded_first (sat : X → W → Prop) (orig : Nat → (Nat → X) → (Nat → W) → W)
    (d : W) (xs : Nat → X) (ys : Nat → W) :
    guarded sat orig d 0 xs ys = orig 0 xs ys := by
  apply guarded_eq_if_valid
  intro j h
  exact False.elim (Nat.not_lt_zero j h)

theorem guarded_disjunction_preserved (sat : X → W → Prop)
    (orig : Nat → (Nat → X) → (Nat → W) → W)
    (d : W) (r : Nat) (xs : Nat → X) (ys : Nat → W)
    (h : ∃ i, i < r ∧ (¬ sat (xs i) (ys i) ∨ sat (xs i) (orig i xs ys))) :
    ∃ i, i < r ∧ (¬ sat (xs i) (ys i) ∨ sat (xs i) (guarded sat orig d i xs ys)) := by
  classical
  by_cases hv : ∃ j, j < r ∧ ¬ sat (xs j) (ys j)
  · obtain ⟨j,hj,hn⟩ := hv
    exact ⟨j,hj,Or.inl hn⟩
  · have hs : ∀ j, j < r → sat (xs j) (ys j) := by
      intro j hj
      by_cases hn : sat (xs j) (ys j)
      · exact hn
      · exact False.elim (hv ⟨j,hj,hn⟩)
    obtain ⟨i,hi,hd⟩ := h
    have hg : guarded sat orig d i xs ys = orig i xs ys :=
      guarded_eq_if_valid sat orig d i xs ys (fun j hj => hs j (Nat.lt_trans hj hi))
    exact ⟨i,hi,by rw [hg]; exact hd⟩

theorem guarded_unsat_diagonal_constant (sat : X → W → Prop)
    (orig : Nat → (Nat → X) → (Nat → W) → W)
    (d : W) (F : X) (i : Nat) (hi : 0 < i) (h : ∀ y, ¬ sat F y) (y : W) :
    guarded sat orig d i (fun _ => F) (fun _ => y) = d := by
  exact guarded_eq_if_invalid sat orig d i _ _ 0 hi (h y)

/-- Tagged output, with an explicit dummy row; its support counts solutions plus one. -/
def tagged (s : W → Bool) : Option W → Option W
  | none => none
  | some y => if s y then some y else none

def hot [DecidableEq W] (s : W → Bool) (row col : Option W) : Int :=
  if tagged s row = col then 1 else 0

def minor [DecidableEq W] (s : W → Bool) (y : W) : Int :=
  hot s none none * hot s (some y) (some y) -
  hot s none (some y) * hot s (some y) none

theorem dummy_row [DecidableEq W] (s : W → Bool) : hot s none none = 1 := by
  simp [hot, tagged]

theorem dummy_offdiag [DecidableEq W] (s : W → Bool) (y : W) :
    hot s none (some y) = 0 := by
  simp [hot, tagged]

theorem minor_of_true [DecidableEq W] (s : W → Bool) (y : W) (h : s y = true) :
    minor s y = 1 := by
  simp [minor, hot, tagged, h]

theorem minor_of_false [DecidableEq W] (s : W → Bool) (y : W) (h : s y = false) :
    minor s y = 0 := by
  simp [minor, hot, tagged, h]

theorem minor_zero_iff [DecidableEq W] (s : W → Bool) (y : W) :
    minor s y = 0 ↔ s y = false := by
  cases h : s y
  · simp [minor_of_false s y h]
  · simp [minor_of_true s y h]

theorem all_minors_zero_iff [DecidableEq W] (s : W → Bool) :
    (∀ y, minor s y = 0) ↔ (∀ y, s y = false) := by
  constructor
  · intro h y
    exact (minor_zero_iff s y).mp (h y)
  · intro h y
    exact (minor_zero_iff s y).mpr (h y)

theorem tagged_is_default_iff (s : W → Bool) (y : W) :
    tagged s (some y) = none ↔ s y = false := by
  cases h : s y <;> simp [tagged, h]

theorem tagged_is_identity_iff (s : W → Bool) (y : W) :
    tagged s (some y) = some y ↔ s y = true := by
  cases h : s y <;> simp [tagged, h]

end Cycle1141
