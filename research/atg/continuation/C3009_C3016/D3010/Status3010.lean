import Std
namespace ATG.Status3010

-- Timely deterministic constant-sign machine, separately supplied
-- genuine YES witness, actual submitted NO challenge.
def Pass (s : Bool) (V : F → W → Prop) (f : F) (w : W) : Prop :=
  (s=true ∧ ∃ a, V f a) ∨ (s=false ∧ ¬V f w)

def sat (V : F → W → Prop) (f : F) : Prop := ∃ a, V f a

theorem status_yes_pass (V : F → W → Prop) (f : F) (w : W)
    (h : sat V f) : Pass true V f w :=
  Or.inl ⟨rfl,h⟩

theorem status_no_pass (V : F → W → Prop) (f : F) (w : W)
    (h : ¬sat V f) : Pass false V f w :=
  Or.inr ⟨rfl,fun hw => h ⟨w,hw⟩⟩

theorem matching_status_pass (s : Bool) (V : F → W → Prop)
    (f : F) (w : W) (h : sat V f ↔ s=true) :
    Pass s V f w := by
  cases s
  · exact status_no_pass V f w (fun hsat => Bool.noConfusion (h.mp hsat))
  · exact status_yes_pass V f w (h.mpr rfl)

theorem fail_forces_opposite (s : Bool) (V : F → W → Prop)
    (f : F) (w : W) (h : ¬Pass s V f w) :
    (s=true ∧ ¬ sat V f) ∨ (s=false ∧ V f w) := by
  cases s
  · exact Or.inr ⟨rfl,Classical.byContradiction (fun hn => h (Or.inr ⟨rfl,hn⟩))⟩
  · exact Or.inl ⟨rfl,fun hv => h (Or.inl ⟨rfl,hv⟩)⟩

-- The first query hmatch the true machine sign. Any attained
-- failing query must have different satisfiability status.
theorem actual_status_change (s : Bool) (V : F → W → Prop)
    (first last : F) (w : W)
    (hmatch : sat V first ↔ s=true) (fails : ¬Pass s V last w) :
    ¬(sat V first ↔ sat V last) := by
  intro same
  exact fails (matching_status_pass s V last w (same.symm.trans hmatch))

-- Arbitrarily many later queries at the same satisfiability status
-- cannot win when the initial status hmatch sign.
theorem same_status_all_pass (s : Bool) (V : F → W → Prop)
    (first : F) (queries : List (F × W))
    (hmatch : sat V first ↔ s=true)
    (same : ∀ q ∈ queries, sat V q.1 ↔ sat V first) :
    ∀ q ∈ queries, Pass s V q.1 q.2 :=
  fun q h => matching_status_pass s V q.1 q.2 ((same q h).trans hmatch)

#print axioms status_yes_pass
#print axioms status_no_pass
#print axioms matching_status_pass
#print axioms fail_forces_opposite
#print axioms actual_status_change
#print axioms same_status_all_pass
end ATG.Status3010
