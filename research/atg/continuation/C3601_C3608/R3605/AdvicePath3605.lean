import Std
namespace R3605

/-- Unfolded finite adaptive query tree. This is a semantic abstraction,
not the historical machine parser or a resource-cost formalization. -/
inductive Tree where
  | leaf (output : Nat)
  | ask (query : Nat) (no yes : Tree)

inductive Strict : List Bool → List Bool → Prop where
  | zeroOne (x y : List Bool) : Strict (false::x) (true::y)
  | same (b : Bool) {x y : List Bool} : Strict x y → Strict (b::x) (b::y)

/-- Feasible answers may deliberately say NO on a true query;
a YES is permitted only with genuine existential verification. -/
inductive Feasible (truth : Nat → Bool) : Tree → List Bool → Nat → Prop where
  | leaf (v : Nat) : Feasible truth (.leaf v) [] v
  | no (q : Nat) (l r : Tree) {xs : List Bool} {v : Nat} :
      Feasible truth l xs v → Feasible truth (.ask q l r) (false::xs) v
  | yes (q : Nat) (l r : Tree) {xs : List Bool} {v : Nat} :
      truth q = true → Feasible truth r xs v → Feasible truth (.ask q l r) (true::xs) v

def correct (truth : Nat → Bool) : Tree → List Bool × Nat
  | .leaf v => ([],v)
  | .ask q l r =>
      if truth q then (true::(correct truth r).1,(correct truth r).2)
      else (false::(correct truth l).1,(correct truth l).2)

theorem correct_feasible (truth : Nat → Bool) (t : Tree) :
    Feasible truth t (correct truth t).1 (correct truth t).2 := by
  induction t with
  | leaf v => exact Feasible.leaf v
  | ask q l r ihl ihr =>
    cases h : truth q with
    | false => simpa [correct,h] using Feasible.no q l r ihl
    | true => simpa [correct,h] using Feasible.yes q l r h ihr

theorem feasible_eq_or_smaller {truth t xs v} (h : Feasible truth t xs v) :
    (xs = (correct truth t).1 ∧ v = (correct truth t).2) ∨
      Strict xs (correct truth t).1 := by
  induction h with
  | leaf v => exact Or.inl ⟨rfl,rfl⟩
  | @no q l r xs v h ih =>
    cases hq : truth q with
    | true => exact Or.inr (by simpa [correct,hq] using Strict.zeroOne xs (correct truth r).1)
    | false =>
      rcases ih with ⟨h1,h2⟩ | hh
      · exact Or.inl (by simp [correct,hq,h1,h2])
      · exact Or.inr (by simpa [correct,hq] using Strict.same false hh)
  | @yes q l r xs v hq h ih =>
    rcases ih with ⟨h1,h2⟩ | hh
    · exact Or.inl (by simp [correct,hq,h1,h2])
    · exact Or.inr (by simpa [correct,hq] using Strict.same true hh)

theorem strict_irrefl {xs : List Bool} : ¬ Strict xs xs := by
  induction xs with
  | nil => intro h; cases h
  | cons b xs ih =>
    intro h
    cases h with
    | same _ h => exact ih h

/-- Enumerated advice candidates need not all be correct. One correct
candidate and exact YES validation suffice, with no proof of NO. -/
theorem roster_max_correct {truth : Nat → Bool} {t : Tree}
    {roster : List (List Bool × Nat)} {xs : List Bool} {v : Nat}
    (htrue : correct truth t ∈ roster)
    (hsel : Feasible truth t xs v)
    (hmax : ∀ z ∈ roster, ¬ Strict xs z.1) :
    xs = (correct truth t).1 ∧ v = (correct truth t).2 := by
  rcases feasible_eq_or_smaller hsel with h | h
  · exact h
  · exact False.elim (hmax _ htrue h)

end R3605
#print axioms R3605.correct_feasible
#print axioms R3605.feasible_eq_or_smaller
#print axioms R3605.strict_irrefl
#print axioms R3605.roster_max_correct
