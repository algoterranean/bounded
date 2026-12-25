import Std
namespace TrackA

-- Local PI-42 step. A flagged parity on a shifted vector recovers the original.
theorem undo_shift (x v : Bool) : (x ^^ v) ^^ v = x := by
  cases x <;> cases v <;> rfl

-- Switching one selected input toggles the final bit after the same suffix.
theorem toggle_suffix (pref original suffix : Bool) :
    ((pref ^^ (!original)) ^^ suffix) ≠ ((pref ^^ original) ^^ suffix) := by
  cases pref <;> cases original <;> cases suffix <;> decide

-- Aggregate change accounting. H is the number of coordinates of the
-- opposite selection and D the code distance, both at least delta times R.
theorem sensitivity_count (R H D L changes : Nat)
    (split : H ≤ L + L + changes) (distinct : changes * D ≤ R * L)
    (gap : (L + L) * D + R * L < H * D) : False := by
  have v := Nat.mul_le_mul_right D split
  rw [Nat.add_mul] at v
  omega

-- The eventual common failure with threshold c*m*m implies arbitrary floors.
theorem common_long {E Y : Type} (raw : E → Nat) (len : Y → Nat)
    (failure : E → Y → Prop) (c a : Nat)
    (all : ∀ m n : Nat, a ≤ m → c*m*m ≤ n → 3 ∣ n →
      ∃ y, len y = n ∧ ∀ e, raw e ≤ m → failure e y) :
    ∀ e b, ∃ y, b ≤ len y ∧ failure e y := by
  intro e b
  let m := a + raw e
  let s := c*m*m + b
  obtain ⟨y,h,f⟩ := all m (3*s) (by unfold m; omega)
    (by unfold s; omega) ⟨s, rfl⟩
  exact ⟨y, by rw [h]; unfold s; omega, f e (by unfold m; omega)⟩

#print axioms undo_shift
#print axioms toggle_suffix
#print axioms sensitivity_count
#print axioms common_long
end TrackA
