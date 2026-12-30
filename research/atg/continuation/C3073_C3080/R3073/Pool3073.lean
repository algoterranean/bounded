import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Pool3073
open Finset
theorem enough_unused {m c : Nat} (used : Finset (Fin m))
    (h : used.card + c < m) :
    c < (Finset.univ \ used).card := by
  have hsub : used ⊆ Finset.univ := Finset.subset_univ _
  simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  omega

theorem choose_actual_unused {m : Nat} (used : Finset (Fin m))
    (switch : Fin m → Bool) (hzero : ∀ i ∈ used, switch i = false)
    (hnz : ∃ i, switch i = true) :
    ∃ i, switch i = true ∧ i ∉ used := by
  obtain ⟨i,hi⟩ := hnz
  refine ⟨i,hi,?_⟩
  intro hu
  have hz := hzero i hu
  simp_all

theorem mutate_disjoint {I V : Type} [DecidableEq I]
    (old new : I → V) (group prior : Finset I)
    (h : ∀ i, i ∉ group → new i = old i)
    (hd : Disjoint group prior) (i : I) (hi : i ∈ prior) :
    new i = old i := by
  apply h
  intro hg
  exact Finset.disjoint_left.mp hd hg hi

theorem allocated_bound {m c r L a : Nat}
    (h : 1 + r*L + c < m) (ha : a ≤ 1 + r*L) :
    a+c < m := by omega

#print axioms enough_unused
#print axioms choose_actual_unused
#print axioms mutate_disjoint
#print axioms allocated_bound
end Pool3073
