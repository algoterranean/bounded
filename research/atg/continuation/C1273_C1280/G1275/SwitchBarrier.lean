import Std
set_option autoImplicit false
namespace SwitchBarrier1275

def decorated (z : Bool) (V U xZero yZero : Prop) : Prop :=
  (z = false → V) ∧ (z = false → xZero) ∧
  (z = true → U) ∧ (z = true → yZero)

-- Exact logical branch restriction (no PC proof calculus formalized here).
theorem decorated_iff {z : Bool} {V U xZero yZero : Prop}
    (hU : ¬ U) : decorated z V U xZero yZero ↔ z = false ∧ V ∧ xZero := by
  cases z <;> simp [decorated, hU]

theorem unique_lift {X Y : Type} {v : Y → Prop} {u : X → Prop}
    (x0 : X) (y0 : Y) (hv : v y0)
    (uv : ∀ y, v y → y = y0) (hu : ∀ x, ¬ u x) :
    decorated false (v y0) (u x0) (x0 = x0) (y0 = y0) ∧
    ∀ z x y, decorated z (v y) (u x) (x = x0) (y = y0) →
      z = false ∧ x = x0 ∧ y = y0 := by
  constructor
  · exact (decorated_iff (hu x0)).mpr ⟨rfl,hv,rfl⟩
  · intro z x y hz
    rcases (decorated_iff (hu x)).mp hz with ⟨h1,h2,h3⟩
    exact ⟨h1,h3,uv y h2⟩

-- A wrong branch being accepted by a relaxation does not imply real feasibility.
theorem false_branch_excluded {U : Prop} (hu : ¬ U) :
    ¬ decorated true True U True True := by
  intro hd
  exact hu (hd.2.2.1 rfl)

#print axioms decorated_iff
#print axioms unique_lift
#print axioms false_branch_excluded
end SwitchBarrier1275
