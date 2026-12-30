import Std
set_option autoImplicit false
namespace Cycle1169

-- A checked elimination list is a sorted sublist of all actually bad tags.
theorem exhausted (bad elim : List Nat) (r : Nat)
    (hs : elim.Sublist bad) (he : elim.length = r)
    (hb : bad.length ≤ r) : elim = bad := by
  have hl := hs.length_le
  apply hs.eq_of_length
  omega

def Accepts (verifies : Nat → Nat → Prop) (elim : List Nat) (x : Nat) : Prop :=
  ∃ i, i ∉ elim ∧ verifies i x

theorem eliminated_sound (bad elim : List Nat) (r : Nat)
    (verifies : Nat → Nat → Prop) (Good : Nat → Prop)
    (hs : elim.Sublist bad) (he : elim.length = r) (hb : bad.length ≤ r)
    (bad_complete : ∀ i x, verifies i x → ¬ Good x → i ∈ bad)
    (x : Nat) (h : Accepts verifies elim x) : Good x := by
  classical
  obtain ⟨i,hi,hv⟩ := h
  by_cases hg : Good x
  · exact hg
  · have hbad := bad_complete i x hv hg
    rw [exhausted bad elim r hs he hb] at hi
    exact False.elim (hi hbad)

theorem correct_tag_survives
    (bad elim : List Nat) (verifies : Nat → Nat → Prop) (Good : Nat → Prop)
    (i : Nat) (hi : i ∉ bad) (hs : elim.Sublist bad)
    (complete : ∀ x, Good x → verifies i x)
    (x : Nat) (hg : Good x) : Accepts verifies elim x := by
  exact ⟨i,fun hm => hi (hs.subset hm),complete x hg⟩

theorem exact_after_elimination
    (bad elim : List Nat) (r : Nat)
    (verifies : Nat → Nat → Prop) (Good : Nat → Prop)
    (hs : elim.Sublist bad) (he : elim.length = r) (hb : bad.length ≤ r)
    (bad_complete : ∀ i x, verifies i x → ¬ Good x → i ∈ bad)
    (i : Nat) (hi : i ∉ bad) (complete : ∀ x, Good x → verifies i x)
    (x : Nat) : Accepts verifies elim x ↔ Good x := by
  constructor
  · exact eliminated_sound bad elim r verifies Good hs he hb bad_complete x
  · exact correct_tag_survives bad elim verifies Good i hi hs complete x

-- A maximal stratum only needs the upper bound on its own selected region.
theorem selected_region (bad elim : Nat → List Nat) (S : Nat → Prop)
    (r m : Nat) (hm : S m)
    (region_bound : ∀ m, S m → (bad m).length ≤ r)
    (checked : (elim m).Sublist (bad m) ∧ (elim m).length = r) :
    elim m = bad m :=
  exhausted _ _ r checked.1 checked.2 (region_bound _ hm)

-- Without maximality, even an honest elimination certificate can leave a
-- false positive. The actual counterexample is checked, not asserted by axiom.
example : Accepts (fun i x => i = 1 ∧ x = 7) [0] 7 :=
  ⟨1, by decide, by decide⟩

-- The actual target bound at a fixed prefix is supplied by a single
-- common exponent for the finitely many preceding programs.
theorem max_bound (cost : Nat → Nat) (m R j : Nat)
    (h : ∀ i, i ≤ j → cost i ≤ m^R)
    (i : Nat) (hi : i ≤ j) : cost i ≤ m^R :=
  h i hi

#print axioms exhausted
#print axioms eliminated_sound
#print axioms correct_tag_survives
#print axioms exact_after_elimination
#print axioms selected_region
#print axioms max_bound
end Cycle1169
