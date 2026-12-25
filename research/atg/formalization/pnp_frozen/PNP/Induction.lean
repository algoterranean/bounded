/-!
# Induction and Recursion

This file explores induction as recursion. Each inductive type comes with
a recursor whose type matches the induction principle — proofs by induction
ARE programs by recursion.

## Key Insights
- Induction principles have the same shape as fold/recursion combinators
- `Nat.rec : motive 0 → (∀ n, motive n → motive (n+1)) → ∀ n, motive n`
  is both the recursor (build a value) and the induction principle
  (build a proof). It's the SAME term, used in different modes.
- Strong (well-founded) induction is derivable from structural induction.
-/

namespace PNP.Induction

-- ============================================================================
-- Section 1: Addition on Nat
--
-- Lean defines `Nat.add` by recursion on the SECOND argument:
--   n + 0     = n                  (by definition)
--   n + (m+1) = (n + m) + 1        (by definition)
--
-- So lemmas with the recursion variable on the right (`add_zero`, `add_succ`)
-- hold by `rfl`. The symmetric versions require induction on the other side.
-- ============================================================================

section Addition

/-- Right identity for addition (definitional). -/
theorem add_zero (n : Nat) : n + 0 = n := rfl

/-- Successor on the right (definitional). -/
theorem add_succ (n m : Nat) : n + Nat.succ m = Nat.succ (n + m) := rfl

/-- Left identity for addition (requires induction). -/
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [add_succ, ih]

/-- Successor on the left (requires induction). -/
theorem succ_add (n m : Nat) : Nat.succ n + m = Nat.succ (n + m) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [add_succ, ih, add_succ]

/-- Commutativity of addition. -/
theorem add_comm (n m : Nat) : n + m = m + n := by
  induction m with
  | zero => rw [add_zero, zero_add]
  | succ k ih => rw [add_succ, succ_add, ih]

/-- Associativity of addition. -/
theorem add_assoc (n m k : Nat) : (n + m) + k = n + (m + k) := by
  induction k with
  | zero => rfl
  | succ j ih => rw [add_succ, add_succ, add_succ, ih]

end Addition

-- ============================================================================
-- Section 2: Ordering on Nat
--
-- Lean's `Nat.le` is defined inductively:
--   inductive Nat.le (n : Nat) : Nat → Prop
--     | refl : Nat.le n n
--     | step : Nat.le n m → Nat.le n (m+1)
--
-- This makes induction on a `≤` proof very natural — the two cases mirror
-- the two ways to construct evidence that `n ≤ m`.
-- ============================================================================

section Ordering

/-- Reflexivity of ≤. -/
theorem le_refl (n : Nat) : n ≤ n := Nat.le.refl

/-- Transitivity, by induction on the second `≤`. -/
theorem le_trans {n m k : Nat} (h1 : n ≤ m) (h2 : m ≤ k) : n ≤ k := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

/-- Stripping a `succ` from both sides preserves `≤`.
    Proved by induction on `m` with `n` generalized. -/
private theorem le_of_succ_le_succ : ∀ {n m : Nat}, Nat.succ n ≤ Nat.succ m → n ≤ m := by
  intro n m h
  induction m generalizing n with
  | zero =>
    cases h with
    | refl => exact Nat.le.refl
    | step h' => cases h'
  | succ k ih =>
    cases h with
    | refl => exact Nat.le.refl
    | step h' => exact Nat.le.step (ih h')

/-- No natural number satisfies `succ n ≤ n`. -/
private theorem not_succ_le_self : ∀ n : Nat, ¬ Nat.succ n ≤ n
  | 0, h => by cases h
  | _ + 1, h => not_succ_le_self _ (le_of_succ_le_succ h)

/-- Antisymmetry: if `n ≤ m` and `m ≤ n`, then `n = m`.
    The `step` case is ruled out by `not_succ_le_self` applied via transitivity. -/
theorem le_antisymm : ∀ {n m : Nat}, n ≤ m → m ≤ n → n = m
  | _, _, .refl, _ => rfl
  | _, _, .step h, h2 => absurd (le_trans h2 h) (not_succ_le_self _)

end Ordering

-- ============================================================================
-- Section 3: Strong Induction
--
-- Strong induction lets us assume `P m` for ALL `m < n`, not just `m = n - 1`.
-- It is derivable from structural induction by a generalization trick:
-- prove `∀ n, ∀ m ≤ n, P m` by structural induction on `n`, then specialize.
-- ============================================================================

section StrongInduction

/-- A natural number `≤ 0` is `0`. -/
private theorem eq_zero_of_le_zero {n : Nat} (h : n ≤ 0) : n = 0 := by
  cases h; rfl

/-- Strong (well-founded) induction on `Nat`. -/
theorem strong_induction {P : Nat → Prop}
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  suffices aux : ∀ n m, m ≤ n → P m by
    intro n; exact aux n n (le_refl n)
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 := eq_zero_of_le_zero hm
    subst hm0
    apply h
    intro l hl
    cases hl
  | succ k ih =>
    intro m hm
    apply h
    intro l hl
    -- hl : l < m (= succ l ≤ m),  hm : m ≤ k+1
    -- so succ l ≤ k+1, hence l ≤ k
    exact ih l (le_of_succ_le_succ (le_trans hl hm))

end StrongInduction

-- ============================================================================
-- Section 4: Lists
--
-- Lists are defined by:
--   inductive List (α : Type u) where
--     | nil  : List α
--     | cons : α → List α → List α
--
-- `++` and `length` recurse on the first argument:
--   [] ++ ys = ys                   (rfl)
--   (x :: xs) ++ ys = x :: (xs++ys) (rfl)
--   [].length = 0                   (rfl)
--   (x :: xs).length = xs.length + 1 (rfl)
-- ============================================================================

section Lists

variable {α : Type}

theorem length_nil : ([] : List α).length = 0 := rfl

theorem length_cons (x : α) (xs : List α) :
    (x :: xs).length = xs.length + 1 := rfl

theorem nil_append (xs : List α) : [] ++ xs = xs := rfl

theorem append_nil : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: xs => by
      show x :: (xs ++ []) = x :: xs
      rw [append_nil xs]

theorem append_assoc : ∀ xs ys zs : List α, (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => by
      show x :: ((xs ++ ys) ++ zs) = x :: (xs ++ (ys ++ zs))
      rw [append_assoc xs ys zs]

theorem length_append (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
      show ys.length = 0 + ys.length
      rw [zero_add]
  | cons _ xs' ih =>
      show (xs' ++ ys).length + 1 = xs'.length + 1 + ys.length
      rw [ih, succ_add]

end Lists

-- ============================================================================
-- Section 5: Curry-Howard — Induction IS Recursion
--
-- The recursor for `Nat`:
--   Nat.rec : {motive : Nat → Sort u} →
--             motive 0 →
--             ((n : Nat) → motive n → motive (n+1)) →
--             (n : Nat) → motive n
--
-- When `motive` lands in `Type`, this builds values by recursion.
-- When `motive` lands in `Prop`, this builds proofs by induction.
-- Same term, different modes — the Curry-Howard correspondence in action.
-- ============================================================================

section CurryHoward

/-- A program built by `Nat` recursion: doubling. -/
def double : Nat → Nat
  | 0     => 0
  | n + 1 => double n + 2

/-- A proof built by `Nat` recursion: every `n` is `≥ 0`.
    Same structural shape as `double` — only the return type differs
    (`Nat` for the program, a `Prop` for the proof). -/
theorem zero_le : ∀ n : Nat, 0 ≤ n
  | 0     => Nat.le.refl
  | n + 1 => Nat.le.step (zero_le n)

end CurryHoward

end PNP.Induction
