import Mathlib.Data.Finset.Card
namespace ATG.Address3082

-- Counts assignments for the selected output bit (first-set label,
-- otherwise the default). Earlier first-set classes have size 2^remaining.
def ones : List Bool → Bool → Nat
 | [], d => if d then 1 else 0
 | a::as, d => (if a then 2^as.length else 0) + ones as d

theorem pow_two_even (n : Nat) : (2^(n+1) : Nat) % 2 = 0 := by
  rw [Nat.pow_succ, Nat.mul_mod]
  simp

theorem first_bit_parity (a : Bool) (as : List Bool) (d : Bool) :
    ones (a::as) d % 2 = if (a::as).getLast? = some (!d) then 1 else 0 := by
  induction as generalizing a with
  | nil => cases a <;> cases d <;> decide
  | cons b bs ih =>
    have hp : (2^((b::bs).length) : Nat) % 2 = 0 := by
      simp only [List.length_cons]
      exact pow_two_even _
    rw [ones,Nat.add_mod]
    have h : (if a then 2^(b::bs).length else 0 : Nat) % 2=0 := by
      cases a with
      | false => rfl
      | true => exact hp
    rw [h, Nat.zero_add, Nat.mod_mod]
    simpa using ih b

theorem odd_product (ns : List Nat) (h : ∀ n∈ns, n%2=1) :
    ns.prod % 2 = 1 := by
  induction ns with
  | nil => decide
  | cons a as ih =>
    rw [List.prod_cons,Nat.mul_mod]
    rw [h a (by simp), ih (by intro n hn; exact h n (by simp [hn]))]

theorem budget_lower (slots gates outputRank chosen : Nat)
    (rank_le : outputRank ≤ chosen)
    (noWarning : ¬ gates + outputRank < slots) :
    slots ≤ gates + chosen := by omega

-- Tight first-set mask recurrence: all earlier masks are disjoint,
-- prefix parity records whether any earlier switch fired.
def firstMask : List Bool → Bool → List Bool
 | [], _ => []
 | x::xs, seen =>
   let u := x && !seen
   u :: firstMask xs (Bool.xor seen u)

theorem prefix_latch (x seen : Bool) :
    Bool.xor seen (x && !seen) = (seen || x) := by
  cases x <;> cases seen <;> decide

theorem firstMask_length (xs : List Bool) (s : Bool) :
    (firstMask xs s).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [firstMask, ih]

-- Reachable target-set bound from the budgeted freeze-and-repair interface.
theorem reachable_palette (m charge : Nat) (R : Finset (Fin m))
    (repair : ∀ forbidden : Finset (Fin m),
      forbidden.card + charge < m → ∃ j∈R, j∉forbidden) :
    m ≤ R.card + charge := by
  by_contra hn
  obtain ⟨j,hR,hnot⟩ := repair R (by omega)
  exact hnot hR

#print axioms reachable_palette
#print axioms pow_two_even
#print axioms first_bit_parity
#print axioms odd_product
#print axioms budget_lower
#print axioms prefix_latch
#print axioms firstMask_length

end ATG.Address3082
