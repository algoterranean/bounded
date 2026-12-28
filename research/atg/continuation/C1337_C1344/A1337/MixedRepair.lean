import Std

-- Abstract local classification; ultrafilter, term-hull, native compiler and
-- Herbrand extraction are handled in external mathematics in NOTE.md.
theorem mixed_old_key_failure
    {F W : Type} (positive negative : F → Prop)
    (accepted : F → Prop) (valid : F → W → Prop)
    (covered : ∀ f, positive f → accepted f)
    (classify : ∀ f, positive f ∨ negative f)
    {f : F} {w : W} (no : ¬ accepted f) (hv : valid f w) :
    negative f ∧ valid f w := by
  refine ⟨?_, hv⟩
  cases classify f with
  | inl hp => exact False.elim (no (covered f hp))
  | inr hn => exact hn

theorem mixed_patch_pair_fresh
    {F W J N : Type} (g : J → N → F) (stored : F → Prop)
    (pairUsed : J → N → Prop) (valid : F → W → Prop)
    (usedStored : ∀ j n, pairUsed j n → stored (g j n))
    {j : J} {n : N} {w : W} (hno : ¬ stored (g j n))
    (_hv : valid (g j n) w) : ¬ pairUsed j n := by
  intro hu
  exact hno (usedStored j n hu)

theorem mixed_success_partition
    {M : Type} (good old large : M → Prop)
    (mustOutput : ∀ m, good m → old m ∨ large m)
    (oldFails : ∀ m, good m → ¬ old m)
    (largeFails : ∀ m, good m → ¬ large m) : ¬ ∃ m, good m := by
  rintro ⟨m,hm⟩
  cases mustOutput m hm with
  | inl ho => exact oldFails m hm ho
  | inr hl => exact largeFails m hm hl

#print axioms mixed_old_key_failure
#print axioms mixed_patch_pair_fresh
#print axioms mixed_success_partition
