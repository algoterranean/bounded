import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SuperBit2743
open Finset

/-- For a finite map, bounded fibers give the actual count of accepted good
seeds; no probability or independence assumption enters this step. -/
theorem bounded_fibers {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (g : X → Y) (good : Finset X) (accept : Finset Y) (B : Nat)
    (bound : ∀ y ∈ accept, (good.filter (fun x => g x = y)).card ≤ B) :
    (good.filter (fun x => g x ∈ accept)).card ≤ accept.card * B := by
  classical
  have hi : (good.filter (fun x => g x ∈ accept)) ⊆
      accept.biUnion (fun y => good.filter (fun x => g x = y)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_biUnion.mpr ⟨g x, hx.2, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
  calc
    _ ≤ (accept.biUnion (fun y => good.filter (fun x => g x = y))).card := card_le_card hi
    _ ≤ ∑ y ∈ accept, (good.filter (fun x => g x = y)).card := card_biUnion_le
    _ ≤ ∑ _y ∈ accept, B := Finset.sum_le_sum bound
    _ = _ := by simp

/-- The actual range-complement errors contain every false accepted image
and every false rejected nonimage. -/
theorem range_error_counts {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (g : X → Y) (accept : Finset Y) :
    let R := (univ : Finset X).image g
    let E := (accept ∩ R).card + ((univ \ R) \ accept).card
    (accept ∩ R).card ≤ E ∧ Fintype.card Y ≤ Fintype.card X + E + accept.card := by
  classical
  dsimp
  constructor
  · omega
  · have hr := card_image_le (s := (univ : Finset X)) (f := g)
    have hout := card_sdiff_of_subset (show (univ : Finset X).image g ⊆ (univ : Finset Y) from subset_univ _)
    have hcov := card_sdiff_add_card_inter ((univ : Finset Y) \ univ.image g) accept
    have hl := card_le_card (show ((univ : Finset Y) \ univ.image g) ∩ accept ⊆ accept from inter_subset_right)
    simp only [card_univ] at hr hout
    omega

/-- Exact probability arithmetic: if the generator mass on bad fibers is
at most eta, and U-error epsilon, the one-sided distinguishing gap is at
least 1 - rho - eta - (1+B*q)*epsilon.
Here rho bounds the image fraction and q bounds |Y|/|X|. -/
theorem gap_bound (u v eps eta rho B q : ℝ)
    (lo : 1 - rho - eps ≤ u) (hi : v ≤ eta + B*q*eps) :
    1 - rho - eta - (1 + B*q)*eps ≤ u-v := by linarith

theorem half_range_constant_gap (u v eps eta B q : ℝ)
    (lo : 1 - (1/2 : ℝ) - eps ≤ u) (hi : v ≤ eta + B*q*eps)
    (smooth : eta ≤ 1/8) (paid : (1+B*q)*eps ≤ 1/8) :
    (1/4 : ℝ) ≤ u-v := by
  have h := gap_bound u v eps eta (1/2) B q lo hi
  linarith

/-- Padding can only decrease the error of SOME fixed suffix. -/
theorem suffix_fix {X Z : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    (err : X → Z → Nat) :
    ∃ z : Z, (∑ x, err x z) * Fintype.card Z ≤ ∑ z, ∑ x, err x z := by
  classical
  by_contra h
  push_neg at h
  let T := ∑ z, ∑ x, err x z
  have hs : ∑ _z : Z, T < ∑ z : Z, (∑ x, err x z) * Fintype.card Z := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact univ_nonempty
    · intro z hz
      exact h z
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hs
  change Fintype.card Z * T < T * Fintype.card Z at hs
  rw [Nat.mul_comm (Fintype.card Z) T] at hs
  exact (Nat.lt_irrefl _ hs)

#print axioms bounded_fibers
#print axioms range_error_counts
#print axioms gap_bound
#print axioms half_range_constant_gap
#print axioms suffix_fix
end SuperBit2743
