import PNP.Strings

/-! Exhaustive enumeration of binary strings through a length bound. -/

namespace PNP.Strings

/-- Exhaustive finite enumeration, including the empty string at every bound.
    This is for semantic correctness and counterexample experiments, with no
    polynomial running-time claim for the enumeration. -/
def stringsThrough : Nat → List BitString
  | 0 => [[]]
  | bound + 1 => [] ::
      ((stringsThrough bound).map (false :: ·) ++ (stringsThrough bound).map (true :: ·))

theorem mem_stringsThrough (input : BitString) (bound : Nat) :
    input ∈ stringsThrough bound ↔ input.length ≤ bound := by
  induction bound generalizing input with
  | zero => simp [stringsThrough]
  | succ bound ih =>
      cases input with
      | nil => simp [stringsThrough]
      | cons bit rest =>
          cases bit <;> simp [stringsThrough, ih, List.mem_map]

theorem stringsThrough_length (bound : Nat) :
    (stringsThrough bound).length + 1 = 2 ^ (bound + 1) := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
      simp only [stringsThrough, List.length_cons, List.length_append, List.length_map]
      rw [Nat.pow_succ]
      omega

end PNP.Strings
