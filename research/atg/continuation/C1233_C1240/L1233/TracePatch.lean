import Std
namespace CycleL1233
theorem earliest_no_excludes_available
    {K W : Type} (valid : K → W → Prop) (key : K)
    (available : W → Prop)
    (no : ∀ w, available w → ¬ valid key w)
    (w : W) (good : valid key w) :
    ¬ available w := fun h => no w h good

theorem first_occurrence_forces_delayed_witness
    {K W : Type} (valid : K → W → Prop)
    (key : K) (available : W → Prop) (eventual : W)
    (verifies : valid key eventual)
    (sawNo : ∀ w, available w → ¬ valid key w) :
    ¬ ∃ w, available w ∧ w = eventual := by
  rintro ⟨w, hw, h⟩
  exact sawNo w hw (h ▸ verifies)

def patch {K W : Type} [DecidableEq K] (T : K → Option W) (k : K) (w : W) :
    K → Option W := fun x => if x = k then some w else T x

theorem patch_preserves_positive {K W : Type} [DecidableEq K]
    (T : K → Option W) (k x : K) (w y : W)
    (miss : T k = none) (hit : T x = some y) :
    patch T k w x = some y := by
  unfold patch
  split
  next h => subst x; rw [miss] at hit; contradiction
  next => exact hit
theorem patch_excludes_old_projection {K W : Type} [DecidableEq K]
    (T : K → Option W) (k : K) (w : W) (miss : T k = none) :
    patch T k w k ≠ T k := by simp [patch, miss]
theorem fixed_key_path_exclusion {K W : Type}
    (T U : K → Option W) (keys : List K) (k : K)
    (hk : k ∈ keys) (changed : T k ≠ U k) :
    keys.map T ≠ keys.map U := by
  intro h
  induction keys with
  | nil => cases hk
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hk with hkey | hmem
    · subst x
      exact changed h.1
    · exact ih hmem h.2
#print axioms earliest_no_excludes_available
#print axioms first_occurrence_forces_delayed_witness
#print axioms patch_preserves_positive
#print axioms patch_excludes_old_projection
#print axioms fixed_key_path_exclusion
end CycleL1233
