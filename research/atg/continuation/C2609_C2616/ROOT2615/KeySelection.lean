import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega
open scoped BigOperators
namespace KeySelection2615
variable {K I : Type} [DecidableEq K] [DecidableEq I]

/-- A common coverage event larger than the union-bound budget of
all paid conflict events has an actual safe key. No independence needed. -/
theorem good_key (cover : Finset K) (indices : Finset I) (bad : I → Finset K)
    (h : ∑ i ∈ indices, (bad i).card < cover.card) :
    ∃ k ∈ cover, ∀ i ∈ indices, k ∉ bad i := by
  classical
  let B := indices.biUnion bad
  have hB : B.card ≤ ∑ i ∈ indices, (bad i).card := Finset.card_biUnion_le
  obtain ⟨k,hk,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hB.trans_lt h)
  refine ⟨k,hk,?_⟩
  intro i hi hki
  exact hn (Finset.mem_biUnion.mpr ⟨i,hi,hki⟩)

/-- Countable local requirements can be satisfied along a cofinal sequence
of distinct scales; the key sequence need not be computable. -/
theorem finite_to_sequence (valid : Nat → K → Prop)
    (requirements : Nat → Nat → K → Prop)
    (hf : ∀ j b : Nat, ∃ m ≥ b, ∃ k, valid m k ∧ ∀ i < j, requirements i m k) :
    ∃ m : Nat → Nat, ∃ k : Nat → K,
      (∀ j, j ≤ m j) ∧ (∀ j, valid (m j) (k j)) ∧
      (∀ i j, i < j → requirements i (m j) (k j)) := by
  classical
  choose m hbound k hv hk using fun j => hf j j
  exact ⟨m,k,hbound,hv,fun i j h => hk j i h⟩

/-- Choose one compatible key at strictly increasing indices. -/
theorem finite_to_increasing (valid : Nat → K → Prop)
    (requirements : Nat → Nat → K → Prop)
    (hf : ∀ j b : Nat, ∃ m ≥ b, ∃ k, valid m k ∧ ∀ i < j, requirements i m k) :
    ∃ m : Nat → Nat, ∃ k : Nat → K,
      (∀ j, m j < m (j+1)) ∧ (∀ j, valid (m j) (k j)) ∧
      (∀ i j, i < j → requirements i (m j) (k j)) := by
  classical
  choose a hab c hc hreq using hf
  let s : Nat → Nat × K := fun j => Nat.rec
    (a 0 0, c 0 0) (fun j prev => (a (j+1) (prev.1+1), c (j+1) (prev.1+1))) j
  refine ⟨fun j => (s j).1, fun j => (s j).2, ?_, ?_, ?_⟩
  · intro j
    change (s j).1 < a (j+1) ((s j).1+1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hab _ _)
  · intro j
    cases j with
    | zero => exact hc 0 0
    | succ j =>
      exact hc (j+1) ((s j).1+1)
  · intro i j hij
    cases j with
    | zero => omega
    | succ j => exact hreq (j+1) ((s j).1+1) i hij

/-- Marginal nonempty coverage is not a common coverage event. -/
theorem marginal_not_joint :
    (∃ x : Bool, x = true) ∧ (∃ x : Bool, x = false) ∧
    ¬ (∃ x : Bool, x = true ∧ x = false) := by
  decide

#print axioms good_key
#print axioms finite_to_sequence
#print axioms finite_to_increasing
#print axioms marginal_not_joint
end KeySelection2615
