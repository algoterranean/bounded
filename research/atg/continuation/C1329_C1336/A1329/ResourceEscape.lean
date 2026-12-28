import Std

-- Abstract finite-prefix logic. Native serialization and growth estimates
-- are external mathematics, not claimed to be implemented in this module.
theorem prefix_escape
    {M C : Type} (valid : M → C → Prop)
    (prefixWithin : M → Nat → Prop) (decode : M → Nat → C)
    (replay : M → Nat → C)
    (agree : ∀ m i, prefixWithin m i → replay m i = decode m i)
    (replayFails : ∀ m i, ¬ valid m (replay m i))
    {m : M} {i : Nat} (h : valid m (decode m i)) : ¬ prefixWithin m i := by
  intro hw
  apply replayFails m i
  rw [agree m i hw]
  exact h

theorem degree_guard_escape
    {M C : Type} (deg budget : M → Nat) (valid : M → C → Prop)
    (full capped : M → C)
    (agree : ∀ m, deg m ≤ budget m → capped m = full m)
    (fail : ∀ m, ¬ valid m (capped m)) {m : M}
    (h : valid m (full m)) : budget m < deg m := by
  apply Nat.lt_of_not_ge
  intro hd
  apply fail m
  rw [agree m hd]
  exact h

theorem slow_local_upgrade
    {W : Type} (valid : W → Prop) (R N : Prop)
    {empty out : W} (hR : R) (hN : N)
    (hempty : ¬ valid empty) (hout : valid out) :
    (R ∧ (N → ¬ valid empty)) ∧ ¬ (R ∧ (N → ¬ valid out)) := by
  refine ⟨⟨hR, fun _ => hempty⟩, ?_⟩
  intro h
  exact h.2 hN hout

#print axioms prefix_escape
#print axioms degree_guard_escape
#print axioms slow_local_upgrade
