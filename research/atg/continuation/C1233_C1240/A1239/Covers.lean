import Std
namespace A1239
theorem cover_excludes_delayed_valid {W : Type} (valid : W → Prop) (L : List W)
    (no : ∀ w ∈ L, ¬ valid w)
    (cover : (∃ w, valid w) → ∃ w ∈ L, valid w) :
    ¬ ∃ w, valid w := by
  intro h
  obtain ⟨w, hw, hv⟩ := cover h
  exact no w hw hv

def put {K W : Type} [DecidableEq K] (T : K → Option W) (k : K) (w : W) : K → Option W :=
  fun x => if x = k then some w else T x

theorem put_changes_negative {K W : Type} [DecidableEq K]
    (T : K → Option W) (k : K) (w : W) (miss : T k = none) : put T k w k ≠ T k := by
  simp [put, miss]

theorem put_preserves_stored {K W : Type} [DecidableEq K]
    (T : K → Option W) (k x : K) (w y : W)
    (miss : T k = none) (hit : T x = some y) : put T k w x = some y := by
  unfold put
  split
  next h => subst x; rw [miss] at hit; contradiction
  next => exact hit

theorem old_path_not_repeated {K W : Type} (R S : K → Option W) (keys : List K)
    (k : K) (hk : k ∈ keys) (old : R k = none) (new : ∃ w, S k = some w) :
    keys.map R ≠ keys.map S := by
  obtain ⟨w, hw⟩ := new
  intro h
  induction keys with
  | nil => cases hk
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hk with hkey | hmem
    · subst x; rw [old, hw] at h; cases h.1
    · exact ih hmem h.2

theorem covered_answer_inherits {A : Type} (C : List A) (a : A) (P : A → Prop)
    (h : a ∈ C) (safe : ∀ x ∈ C, P x) : P a := safe a h

#print axioms cover_excludes_delayed_valid
#print axioms put_changes_negative
#print axioms put_preserves_stored
#print axioms old_path_not_repeated
#print axioms covered_answer_inherits
end A1239
