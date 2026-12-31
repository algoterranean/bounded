import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
namespace ATG.Board3228
open scoped BigOperators

/-- Finite union-bound kernel for both majority sampling and common board sampling. -/
theorem union_avoid {I S : Type*} [Fintype I] [Fintype S]
    (bad : I → Finset S) (h : (∑ i : I, (bad i).card) < (Finset.univ : Finset S).card) :
    ∃ s : S, ∀ i, s ∉ bad i := by
  classical
  let B := Finset.univ.biUnion bad
  have hB : B.card ≤ ∑ i : I, (bad i).card := Finset.card_biUnion_le
  by_contra hn
  simp only [not_exists, not_forall, not_not] at hn
  have hb : B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro s
    obtain ⟨i, hi⟩ := hn s
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  rw [hb] at hB
  exact (Nat.not_lt_of_ge hB) h

theorem board_probability_bound (m : Nat) :
    2^(m+1)*2^(3*(m+1)) < 3^(3*(m+1)) := by
  have h : 16^(m+1) < 27^(m+1) :=
    Nat.pow_lt_pow_left (by decide : 16<27) (by omega)
  convert h using 1 <;> rw [pow_mul]
  · rw [← mul_pow];rfl
  · rfl

def firstBad (xs : List Bool) : Option Nat :=
  match xs with
  | [] => none
  | false :: _ => some 0
  | true :: ys => (firstBad ys).map Nat.succ

theorem firstBad_none (xs : List Bool) :
    firstBad xs = none ↔ ∀ b ∈ xs, b = true := by
  induction xs with
  | nil => simp [firstBad]
  | cons hd tl ih =>
    cases hd <;> simp [firstBad,ih]

theorem firstBad_of_exists (xs : List Bool) (h : false ∈ xs) :
    ∃ i, firstBad xs = some i := by
  cases e:firstBad xs with
  | none =>
    have z := (firstBad_none xs).mp e false h
    contradiction
  | some i => exact ⟨i,rfl⟩

#print axioms union_avoid
#print axioms board_probability_bound
#print axioms firstBad_none
#print axioms firstBad_of_exists
end ATG.Board3228
