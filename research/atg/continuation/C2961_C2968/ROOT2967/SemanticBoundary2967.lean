import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

namespace SemanticBoundary2967
open Finset

theorem exact_guess_bound {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] (h : A → B) (guess : B → A) :
    (univ.filter fun x => guess (h x) = x).card ≤ Fintype.card B := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn h
  · intro x hx
    exact Finset.mem_coe.mpr (mem_univ _)
  · intro x hx y hy eq
    have h1 : guess (h x) = x := (mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 : guess (h y) = y := (mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact h1.symm.trans ((congrArg guess eq).trans h2)

theorem successes_bounded_by_collision_and_codomain {A B : Type} [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (h : A → B)
    (guess : B → A) :
    (univ.filter fun x => h (guess (h x)) = h x).card ≤
      (univ.filter fun x => h (guess (h x)) = h x ∧ guess (h x) ≠ x).card +
      Fintype.card B := by
  classical
  let C := univ.filter fun x => h (guess (h x)) = h x ∧ guess (h x) ≠ x
  let E := univ.filter fun x => guess (h x) = x
  have sub : (univ.filter fun x => h (guess (h x)) = h x) ⊆ C ∪ E := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    by_cases he : guess (h x) = x
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, he⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, hh, he⟩))
  exact (card_le_card sub).trans ((card_union_le C E).trans
    (Nat.add_le_add_left (exact_guess_bound h guess) _))

theorem outside_range_bound {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq B] (c : A → B) :
    Fintype.card B - Fintype.card A ≤
      (univ \ (univ.image c)).card := by
  classical
  rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ]
  exact Nat.sub_le_sub_left (card_image_le.trans_eq card_univ) _

theorem all_bad_seeds_inside_range {A B Y : Type} (c : A → B) (r : B → Y)
    (Good : Y → Prop) (hc : ∀ b, b ∉ Set.range c → Good (r b)) :
    ∀ b, ¬ Good (r b) → b ∈ Set.range c := by
  intro b bad
  by_contra hn
  exact bad (hc b hn)

theorem certified_totality_separation {Input Output : Type}
    (R : Input → Output → Prop)
    (Std Model : Input → Output → Prop)
    (stdTotal : ∀ x, ∃ y, Std x y)
    (modelMissing : Input) (hm : ∀ y, ¬ Model modelMissing y)
    (modelToR : ∀ x y, R x y ↔ Model x y) :
    (∀ x, ∃ y, Std x y) ∧ ¬ (∀ x, ∃ y, R x y) := by
  exact ⟨stdTotal, fun h => by
    obtain ⟨y, hy⟩ := h modelMissing
    exact hm y ((modelToR modelMissing y).mp hy)⟩

#print axioms exact_guess_bound
#print axioms successes_bounded_by_collision_and_codomain
#print axioms outside_range_bound
#print axioms all_bad_seeds_inside_range
#print axioms certified_totality_separation
end SemanticBoundary2967
