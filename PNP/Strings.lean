import PNP.Induction

/-!
# Binary Strings

This file defines the input type for Turing machines: finite binary strings.
A `BitString` is just a `List Bool`. We also define prefix/suffix/substring
relations and prove their basic properties.

## Key Insights
- `BitString` is a `List`, so all list machinery applies.
- "s is a prefix of t" is an existential: there exists a `rest` with `t = s ++ rest`.
- Prefix is a partial order on `BitString`: reflexive, transitive, antisymmetric.
-/

namespace PNP.Strings

/-- A bit: `true` represents `1`, `false` represents `0`. -/
abbrev Bit := Bool

/-- A finite binary string. -/
abbrev BitString := List Bit

-- ============================================================================
-- Section 1: Prefix, Suffix, Substring
-- ============================================================================

section Relations

/-- `s` is a prefix of `t` if `t = s ++ rest` for some `rest`. -/
def IsPrefix (s t : BitString) : Prop := ∃ rest, t = s ++ rest

/-- `s` is a suffix of `t` if `t = rest ++ s` for some `rest`. -/
def IsSuffix (s t : BitString) : Prop := ∃ rest, t = rest ++ s

/-- `s` is a substring of `t` if `t = a ++ s ++ b` for some `a`, `b`. -/
def IsSubstring (s t : BitString) : Prop := ∃ a b, t = a ++ s ++ b

end Relations

-- ============================================================================
-- Section 2: Prefix Properties (Partial Order)
-- ============================================================================

section PrefixOrder

open PNP.Induction

/-- Reflexivity: every string is a prefix of itself.
    Witness `rest = []` and use `append_nil`. -/
theorem prefix_refl (s : BitString) : IsPrefix s s :=
  ⟨[], (append_nil s).symm⟩

/-- Transitivity: prefix-of composes via append. -/
theorem prefix_trans {s t u : BitString} :
    IsPrefix s t → IsPrefix t u → IsPrefix s u := by
  intro ⟨r₁, ht⟩ ⟨r₂, hu⟩
  refine ⟨r₁ ++ r₂, ?_⟩
  -- u = t ++ r₂ = (s ++ r₁) ++ r₂ = s ++ (r₁ ++ r₂)
  rw [hu, ht, append_assoc]

/-- Helper: appending preserves a list only if the appended part is empty. -/
private theorem eq_nil_of_append_eq_self {α : Type} :
    ∀ (xs ys : List α), xs ++ ys = xs → ys = []
  | [],       ys, h => h
  | _ :: xs', ys, h => by
      -- h : x :: (xs' ++ ys) = x :: xs', inject to get xs' ++ ys = xs'
      injection h with _ htail
      exact eq_nil_of_append_eq_self xs' ys htail

/-- Helper: if `xs ++ ys = []`, then both are `[]`. -/
private theorem append_eq_nil {α : Type} (xs ys : List α) :
    xs ++ ys = [] → xs = [] ∧ ys = [] := by
  intro h
  cases xs with
  | nil      => exact ⟨rfl, h⟩
  | cons _ _ => cases h

/-- Antisymmetry: if `s` is a prefix of `t` and `t` is a prefix of `s`, they are equal. -/
theorem prefix_antisymm {s t : BitString} :
    IsPrefix s t → IsPrefix t s → s = t := by
  intro ⟨r₁, ht⟩ ⟨r₂, hs⟩
  -- ht : t = s ++ r₁,  hs : s = t ++ r₂
  -- substitute to get s = s ++ (r₁ ++ r₂), so r₁ ++ r₂ = []
  have hself : s ++ (r₁ ++ r₂) = s := by rw [← append_assoc, ← ht]; exact hs.symm
  have hempty : r₁ ++ r₂ = [] := eq_nil_of_append_eq_self s (r₁ ++ r₂) hself
  obtain ⟨hr₁, _⟩ := append_eq_nil r₁ r₂ hempty
  -- r₁ = [], so t = s ++ [] = s
  rw [ht, hr₁, append_nil]

/-- `n ≤ n + k` for all naturals — used to bound prefix length. -/
private theorem le_add_right (n k : Nat) : n ≤ n + k := by
  induction k with
  | zero      => exact le_refl n
  | succ _ ih => exact Nat.le.step ih

/-- The length of a prefix is bounded by the length of the whole. -/
theorem prefix_length {s t : BitString} (h : IsPrefix s t) :
    s.length ≤ t.length := by
  obtain ⟨rest, ht⟩ := h
  rw [ht, length_append]
  exact le_add_right s.length rest.length

end PrefixOrder

end PNP.Strings
