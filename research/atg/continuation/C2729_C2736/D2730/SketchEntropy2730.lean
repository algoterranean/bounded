import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace D2730
open Finset Classical
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
variable {K A Y C : Type} [Fintype K] [DecidableEq K] [DecidableEq A]

def fiber (sketch : K → A) (k : K) : Finset K :=
  univ.filter (fun j => sketch j = sketch k)

def heavy (sketch : K → A) (good : K → Prop) (q : Nat) : Finset K :=
  univ.filter (fun k => good k ∧ q ≤ (fiber sketch k).card)

def row (sketch : K → A) (k : K) : Finset (K × K) :=
  ({k} : Finset K).product (fiber sketch k)

theorem row_card (sketch : K → A) (k : K) :
    (row sketch k).card = (fiber sketch k).card := by simp [row]

theorem rows_disjoint (sketch : K → A) (k j : K) (h : k ≠ j) :
    Disjoint (row sketch k) (row sketch j) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have h1' : x.1=k := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
  have h2' : x.1=j := Finset.mem_singleton.mp (Finset.mem_product.mp h2).1
  exact h (h1'.symm.trans h2')

/-- A matching independently sampled sketch certifies every successful
row.  The actual number of accepted pairs is bounded below by
the heavy successful key count times the minimum fiber size. -/
theorem matching_heavy_count (sketch : K → A) (good : K → Prop) (q : Nat) :
    (heavy sketch good q).card*q ≤
     ((univ : Finset (K×K)).filter
       (fun p => good p.1 ∧ sketch p.2 = sketch p.1)).card := by
  let H := heavy sketch good q
  have hdis : ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
      Disjoint (row sketch i) (row sketch j) := by
    intro i _ j _ hij;exact rows_disjoint sketch i j hij
  have hsum : H.card*q ≤ (H.biUnion (row sketch)).card := by
    rw [Finset.card_biUnion hdis]
    calc
      H.card*q = ∑ _i ∈ H, q := by simp
      _ ≤ ∑ i ∈ H, (row sketch i).card := by
        apply Finset.sum_le_sum
        intro i hi
        rw [row_card]
        exact ((Finset.mem_filter.mp hi).2).2
  refine hsum.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨i,hi,hrow⟩ := Finset.mem_biUnion.mp hp
  have he := (Finset.mem_product.mp hrow).1
  rw [Finset.mem_singleton] at he
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [he];exact (Finset.mem_filter.mp hi).2.1
  · rw [he]
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hrow).2).2

-- Pointwise semantic transfer: no assumptions on how the advice was
-- constructed, only that the same sketch really yields a valid code.
theorem accepted_pair (out : K → Y) (sketch : K → A) (decode : Y → A → Option C)
    (eval : C → Y) (k j : K) (hgood : (decode (out k) (sketch k)).map eval = some (out k))
    (hm : sketch j=sketch k) :
    (decode (out k) (sketch j)).map eval = some (out k) := by rw [hm]; exact hgood

theorem actual_pair_lower (out : K → Y) (sketch : K → A)
    (decode : Y → A → Option C) (eval : C → Y) (q : Nat) :
    (heavy sketch (fun k => (decode (out k) (sketch k)).map eval = some (out k)) q).card*q ≤
     ((univ : Finset (K×K)).filter
       (fun p => (decode (out p.1) (sketch p.2)).map eval = some (out p.1))).card := by
  refine (matching_heavy_count sketch
      (fun k => (decode (out k) (sketch k)).map eval = some (out k)) q).trans ?_
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact accepted_pair out sketch decode eval _ _ hp.1 hp.2

#print axioms row_card
#print axioms rows_disjoint
#print axioms matching_heavy_count
#print axioms accepted_pair
#print axioms actual_pair_lower
end
end D2730
