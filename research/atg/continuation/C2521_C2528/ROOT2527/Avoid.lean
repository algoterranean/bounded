import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace Avoid2527

/-- A coefficient vector with a nonzero entry has a nonzero evaluation at a subset of
the support index of that entry, chosen inclusion-minimal by an explicit finite scan. -/
theorem support_eval_nonzero {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (S : Finset (Finset α)) (c : Finset α → R)
    (h : ∃ U ∈ S, c U ≠ 0) :
    ∃ U ∈ S, (∑ V ∈ S.filter (fun V => V ⊆ U), c V) ≠ 0 := by
  classical
  let T := S.filter (fun U => c U ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨U, hU, hc⟩ := h
    exact ⟨U, Finset.mem_filter.mpr ⟨hU, hc⟩⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image T Finset.card hT
  have hUS : U ∈ S := (Finset.mem_filter.mp hU).1
  have hcU : c U ≠ 0 := (Finset.mem_filter.mp hU).2
  refine ⟨U, hUS, ?_⟩
  have hUF : U ∈ S.filter (fun V => V ⊆ U) := Finset.mem_filter.mpr ⟨hUS, Finset.Subset.rfl⟩
  rw [Finset.sum_eq_single U]
  · exact hcU
  · intro V hV hne
    by_contra hcv
    have hvT : V ∈ T := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1, hcv⟩
    have hsub : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.mem_filter.mp hV).2, hne⟩
    exact (Nat.not_lt_of_ge (hmin V hvT)) (Finset.card_lt_card hsub)
  · exact fun hn => False.elim (hn hUF)

/-- A nonzero output feature combination that annihilates every image point yields a
literal avoiding point. No appeal to counting the original image. -/
theorem range_avoidance {X α R : Type} [DecidableEq α] [AddCommMonoid R]
    (g : X → Finset α) (S : Finset (Finset α)) (c : Finset α → R)
    (nonzero : ∃ U ∈ S, c U ≠ 0)
    (ann : ∀ x, (∑ V ∈ S.filter (fun V => V ⊆ g x), c V) = 0) :
    ∃ U ∈ S, ∀ x, g x ≠ U := by
  obtain ⟨U, hUS, hc⟩ := support_eval_nonzero S c nonzero
  refine ⟨U, hUS, ?_⟩
  intro x hx
  apply hc
  rw [← hx]
  exact ann x

/-- Coefficient-to-function transport: a checked zero pullback coefficient vector
annihilates the entire source, at every Boolean input. -/
theorem coefficient_transport {X I O R : Type} [Fintype I] [Fintype O] [CommSemiring R]
    (pull : O → I → R) (inFeat : X → I → R) (outFeat : X → O → R)
    (repr : ∀ x o, outFeat x o = ∑ i, pull o i * inFeat x i)
    (c : O → R) (hc : ∀ i, (∑ o, c o * pull o i) = 0) :
    ∀ x, (∑ o, c o * outFeat x o) = 0 := by
  intro x
  simp only [repr, Finset.mul_sum]
  simp only [← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]

/-- If every feature support is itself in the range, there is no nonzero
annihilator using those features, even over a ring with zero divisors. -/
theorem sparse_range_full_feature_rank {X α R : Type} [DecidableEq α] [AddCommMonoid R]
    (g : X → Finset α) (S : Finset (Finset α)) (c : Finset α → R)
    (lowWeight : ∀ U ∈ S, ∃ x, g x = U)
    (ann : ∀ x, (∑ V ∈ S.filter (fun V => V ⊆ g x), c V) = 0) :
    ∀ U ∈ S, c U = 0 := by
  intro U hu
  by_contra h
  obtain ⟨W, hw, hav⟩ := range_avoidance g S c ⟨U, hu, h⟩ ann
  obtain ⟨x, hx⟩ := lowWeight W hw
  exact hav x hx

/-- An actual feature layout on a disjoint union, including all supports with
a per-block weight cap, obeys the same obstruction even for many copies. -/
theorem replicated_no_annihilator {X α R : Type} [DecidableEq α] [AddCommMonoid R]
    (g : X → Finset α) (S : Finset (Finset α)) (c : Finset α → R)
    (cap : Finset α → Prop) (S_cap : ∀ U ∈ S, cap U)
    (realize : ∀ U, cap U → ∃ x, g x = U)
    (ann : ∀ x, (∑ V ∈ S.filter (fun V => V ⊆ g x), c V) = 0) :
    ∀ U ∈ S, c U = 0 := by
  exact sparse_range_full_feature_rank g S c (fun U hU => realize U (S_cap U hU)) ann

/-- The external coefficient-count criterion works over any finite Z/mZ
with m>1, including nonfields. It is not a bounded-arithmetic proof of
pigeonhole; feasible elimination supplies the witness algorithm over fields. -/
theorem coefficient_kernel {I O : Type} [Fintype I] [Fintype O]
    (m : ℕ) (hm : 1 < m) [NeZero m]
    (pull : O → I → ZMod m)
    (hsize : Fintype.card I < Fintype.card O) :
    ∃ c : O → ZMod m, (∃ o, c o ≠ 0) ∧ ∀ i, (∑ o, c o * pull o i) = 0 := by
  classical
  let f : (O → ZMod m) → (I → ZMod m) := fun c i => ∑ o, c o * pull o i
  have hn : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at hle
    exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right hm hsize)) hle
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  refine ⟨fun o => a o - b o, ?_, ?_⟩
  · by_contra h
    push_neg at h
    apply hne
    funext o
    exact sub_eq_zero.mp (h o)
  · intro i
    simp only [sub_mul, Finset.sum_sub_distrib]
    change f a i - f b i = 0
    rw [hab, sub_self]

#print axioms support_eval_nonzero
#print axioms range_avoidance
#print axioms coefficient_transport
#print axioms sparse_range_full_feature_rank
#print axioms replicated_no_annihilator
#print axioms coefficient_kernel
end Avoid2527
