import PaperIVDecimalCoding1077
import Mathlib.Data.Fintype.Card
namespace ATG.PaperIVCoordinate1077
/-! Exact selection/assignment correspondence in the decimal subset-sum
construction. The clause tally function may come from any literal 3-CNF.
This handles repeated literal occurrences. The weighted-row construction
and formal complexity-class reduction are not claimed here. -/

def selectedValue (b : Bool) : ℕ := if b then 1 else 0

def exactOne (a : Bool × Bool) : Prop := selectedValue a.1 + selectedValue a.2 = 1

def assignmentPair (b : Bool) : Bool × Bool := (b,!b)

@[simp] theorem assignmentPair_exact (b : Bool) : exactOne (assignmentPair b) := by
  cases b <;> simp [exactOne, selectedValue, assignmentPair]

theorem exactOne_pair {a : Bool × Bool} (h : exactOne a) :
    a = assignmentPair a.1 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp [exactOne, selectedValue, assignmentPair] at *

def fillSlack (n : ℕ) : Bool × Bool :=
  if n = 1 then (true,true) else if n = 2 then (false,true) else (true,false)

theorem fillSlack_exact (n : ℕ) (h₁ : 1 ≤ n) (h₃ : n ≤ 3) :
    n + slack (fillSlack n).1 (fillSlack n).2 = 4 := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl <;> decide

theorem fillSlack_unique (n : ℕ) (ab : Bool × Bool) (h₃ : n ≤ 3)
    (h : n + slack ab.1 ab.2 = 4) : ab = fillSlack n := by
  have h₁ := (clause_slack_iff n h₃).mp ⟨ab.1,ab.2,h⟩
  exact Prod.ext (slack_unique n ab.1 ab.2 (fillSlack n).1 (fillSlack n).2 h
    (fillSlack_exact n h₁ h₃)).1
    (slack_unique n ab.1 ab.2 (fillSlack n).1 (fillSlack n).2 h
    (fillSlack_exact n h₁ h₃)).2

abbrev Assign (n : ℕ) := Fin n → Bool
abbrev Picks (n : ℕ) := Fin n → Bool × Bool

def SatAssignments {n m : ℕ} (tally : Assign n → Fin m → ℕ) :=
  {a : Assign n // ∀ j, 1 ≤ tally a j}

def DigitChoices {n m : ℕ} (tally : Assign n → Fin m → ℕ) :=
  {c : Picks n × Picks m // (∀ i, exactOne (c.1 i)) ∧
    ∀ j, tally (fun i => (c.1 i).1) j + slack (c.2 j).1 (c.2 j).2 = 4}

def digitChoicesEquiv {n m : ℕ} (tally : Assign n → Fin m → ℕ)
    (bound : ∀ a j, tally a j ≤ 3) : SatAssignments tally ≃ DigitChoices tally where
  toFun a :=
    ⟨(fun i => assignmentPair (a.val i), fun j => fillSlack (tally a.val j)),
      ⟨fun _ => assignmentPair_exact _, fun j => fillSlack_exact _ (a.property j) (bound _ j)⟩⟩
  invFun c :=
    ⟨fun i => (c.val.1 i).1, fun j => (clause_slack_iff _ (bound _ j)).mp
      ⟨(c.val.2 j).1,(c.val.2 j).2,c.property.2 j⟩⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact (exactOne_pair (c.property.1 i)).symm
    · funext j
      exact (fillSlack_unique _ _ (bound _ j) (c.property.2 j)).symm

/-- The literal per-column constraints admit exactly as many indexed
selections as satisfying truth assignments; equality of the finite
cardinalities uses the actual explicit bijection, not just existence. -/
theorem digit_choices_count {n m : ℕ} (tally : Assign n → Fin m → ℕ)
    (bound : ∀ a j, tally a j ≤ 3)
    [Fintype (SatAssignments tally)] [Fintype (DigitChoices tally)] :
    Fintype.card (SatAssignments tally) = Fintype.card (DigitChoices tally) :=
  Fintype.card_congr (digitChoicesEquiv tally bound)

#print axioms assignmentPair_exact
#print axioms exactOne_pair
#print axioms fillSlack_exact
#print axioms fillSlack_unique
#print axioms digitChoicesEquiv
#print axioms digit_choices_count
end ATG.PaperIVCoordinate1077
