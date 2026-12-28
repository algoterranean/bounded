import Std
namespace CycleZ1651
theorem safe_yes {W : Type} (valid : W → Prop) (J : Prop)
    (v : Bool) (safe : v=false → ∀ w, valid w → J)
    (w : W) (hw : valid w) (hJ : ¬J) : v=true := by
  cases h : v with
  | false => exact False.elim (hJ (safe h w hw))
  | true => rfl
theorem no_protected_joint {X Y : Type} (vx : X → Prop) (vy : Y → Prop)
    (J : Prop) (lift : ∀ x y, vx x → vy y → J)
    (hJ : ¬J) : ¬((∃ x, vx x) ∧ (∃ y, vy y)) := by
  intro h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  exact hJ (lift x y hx hy)
theorem prefix_relative_guard {X Y : Type} (vx : X → Prop) (vy : Y → Prop)
    (J : Prop) (lift : ∀ x y, vx x → vy y → J)
    (x : X) (hx : vx x) : ∀ y, vy y → J := fun y hy => lift x y hx hy
theorem raw_only_guard_impossible {Y : Type} (vy : Y → Prop) (J : Prop)
    (y : Y) (hy : vy y) (hJ : ¬J) : ¬(∀ y, vy y → J) :=
  fun h => hJ (h y hy)
theorem conditional_yes_refute {W : Type} (valid : W → Prop) (ok2 : W → Prop)
    (h : ∀ w, valid w → ¬ok2 w) : ¬∃ w, valid w ∧ ok2 w := by
  intro hp
  obtain ⟨w,hw,ho⟩ := hp
  exact h w hw ho
theorem decoder_safe {P V R W : Type} (K : P → V → R)
    (guard : P → V → Prop) (val : R → W → Prop)
    (neg : ∀ p v, guard p v → ∀ w, ¬val (K p v) w)
    (p : P) (r : R) (v : V) (hg : guard p v) (hr : r=K p v) :
    ∀ w, ¬val r w := by
  rw [hr]
  exact neg p v hg
#print axioms safe_yes
#print axioms no_protected_joint
#print axioms prefix_relative_guard
#print axioms raw_only_guard_impossible
#print axioms conditional_yes_refute
#print axioms decoder_safe
end CycleZ1651
