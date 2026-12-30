import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
namespace LayerPool3081
open Finset
theorem exists_free_target {B R : Nat} (used : Finset (Fin B))
    (hu : used.card ≤ R) (hr : R < B) :
    ∃ j : Fin B, j ∉ used := by
  by_contra h
  push_neg at h
  have he : used = Finset.univ := Finset.eq_univ_of_forall h
  rw [he, Finset.card_univ, Fintype.card_fin] at hu
  omega

theorem repeated_target {B h : Nat} (used : Finset (Fin B))
    (j : Fin B) (hj : j ∉ used)
    (on : Fin B → Fin h → Bool)
    (off : ∀ k, k ≠ j → ∀ i, on k i = false)
    {k : Fin B} {i : Fin h} (hk : on k i = true) :
    k = j ∧ k ∉ used := by
  have he : k = j := by
    by_contra hn
    have hv := off k hn i
    simp_all
  exact ⟨he, he ▸ hj⟩

theorem layer_count {A : Type} [DecidableEq A] (w : List A)
    (h : w.length ≤ R) : w.toFinset.card ≤ R :=
  (List.toFinset_card_le w).trans h

theorem local_affine_budget (h C s rank : Nat) (hh : h = C+1)
    (hc : s+rank ≤ C) : 2*s+rank < h+s := by omega

theorem disjoint_preserve {I V:Type} [DecidableEq I]
    (old new : I→V) (changed used : Finset I)
    (h : ∀ i, i ∉ changed → new i=old i) (hd : Disjoint changed used)
    {i : I} (hi : i ∈ used) : new i=old i := by
  exact h i (fun hc => Finset.disjoint_left.mp hd hc hi)

#print axioms exists_free_target
#print axioms repeated_target
#print axioms layer_count
#print axioms local_affine_budget
#print axioms disjoint_preserve
end LayerPool3081
