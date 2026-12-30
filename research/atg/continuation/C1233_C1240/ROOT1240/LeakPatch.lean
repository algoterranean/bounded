import Std
namespace Root1240
def patch {K W : Type} [DecidableEq K] (T : K → Option W) (k : K) (w : W) : K → Option W := fun x => if x = k then some w else T x
def grows {K W : Type} (T U : K → Option W) : Prop := ∀ x y, T x = some y → U x = some y
theorem patch_extends {K W : Type} [DecidableEq K] (T : K → Option W) (k : K) (w : W) (miss : T k = none) : grows T (patch T k w) := by
  intro x y h
  unfold patch
  split
  next he => subst x; rw [miss] at h; contradiction
  next => exact h
theorem permanent_no_exclusion {K W : Type} [DecidableEq K] (T U : K → Option W) (k : K) (w : W) (miss : T k = none) (growth : grows (patch T k w) U) : U k ≠ T k := by
  have h : patch T k w k = some w := by simp [patch]
  rw [growth k w h, miss]
  simp
theorem vector_diff {K W : Type} (T U : K → Option W) (keys : List K) (k : K) (h : k ∈ keys) (diff : T k ≠ U k) : keys.map T ≠ keys.map U := by
  intro eq
  induction keys with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq] at eq
    rcases List.mem_cons.mp h with h1 | h2
    · subst x; exact diff eq.1
    · exact ih h2 eq.2
theorem no_old_prefix_even_with_other_leak {K W L : Type} (T U : K → Option W) (keys : List K) (k : K) (h : k ∈ keys) (diff : T k ≠ U k) (l l' : L) : (keys.map T, l) ≠ (keys.map U, l') := by
  intro eq
  exact vector_diff T U keys k h diff (congrArg Prod.fst eq)
#print axioms patch_extends
#print axioms permanent_no_exclusion
#print axioms vector_diff
#print axioms no_old_prefix_even_with_other_leak
end Root1240
