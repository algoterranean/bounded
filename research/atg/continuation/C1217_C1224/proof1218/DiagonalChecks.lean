import Std

namespace ATG.C1218

/-- Abstract n-bit word and explicit n-entry table. -/
abbrev Word (n : Nat) := Fin n → Bool

/-- The ordinary diagonal complement avoids every table entry. -/
def avoidTable {n : Nat} (row : Fin n → Word n) : Word n :=
  fun i => !(row i i)

theorem avoidTable_bit_ne {n : Nat} (row : Fin n → Word n) (i : Fin n) :
    avoidTable row i ≠ row i i := by
  unfold avoidTable
  cases row i i <;> decide

theorem avoidTable_ne {n : Nat} (row : Fin n → Word n) (i : Fin n) :
    avoidTable row ≠ row i := by
  intro h
  exact avoidTable_bit_ne row i (congrFun h i)

theorem explicitAvoidance {n : Nat} (row : Fin n → Word n) :
    ∃ w : Word n, ∀ i : Fin n, w ≠ row i :=
  ⟨avoidTable row, avoidTable_ne row⟩

/-- At each round a student sees the preceding teacher indices.
    The canonical teacher history is the list [0,...,i-1]. -/
def canonicalHistory (i : Nat) : List Nat := List.range i

def playerRow {n : Nat} (answer : Nat → List Nat → Word n) :
    Fin n → Word n :=
  fun i => answer i.val (canonicalHistory i.val)

theorem canonicalHistory_length (i : Nat) : (canonicalHistory i).length = i := by
  simp [canonicalHistory]

theorem teacherWinsAll {n : Nat} (answer : Nat → List Nat → Word n) (i : Fin n) :
    ¬ (answer i.val (canonicalHistory i.val) ≠ playerRow answer i) := by
  simp [playerRow]

/-- All finite round disjuncts fail, even though the generated table has
    an explicit avoiding word.  This verifies the finite combinatorial
    core, not the runtime/VPV metatheoretic encoding. -/
theorem finiteRoundDiagonal {n r : Nat} (h : r ≤ n)
    (answer : Nat → List Nat → Word n) :
    (∃ w : Word n, ∀ i : Fin n, w ≠ playerRow answer i) ∧
    (∀ i : Fin r,
      ¬ (answer i.val (canonicalHistory i.val) ≠
          playerRow answer ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)) := by
  constructor
  · exact explicitAvoidance (playerRow answer)
  · intro i
    simp [playerRow]

#print axioms avoidTable_ne
#print axioms explicitAvoidance
#print axioms canonicalHistory_length
#print axioms teacherWinsAll
#print axioms finiteRoundDiagonal

end ATG.C1218
