import PNP.Complexity.ForwardNP.SimLayout

/-!
# Forward direction — Phase 04 layout extension: the marked-tape 2-bit code

The homogeneous `encCell σ = [σ,σ]` layout cannot robustly locate the ntm head:
no fixed marker is unique against ntm-written data, the separator, and the unary
choice region simultaneously (see `doc/plan/np_to_verifier/PROGRESS.md`). The fix
is the standard **marked-tape simulation** with a *2-bit code over `{zero,one}`*,
which frees `mark` to be the unique head flag and `blank` to be the unique
separator:

```
zero  → [zero, zero]      one  → [one, one]
blank → [zero, one]       mark → [one, zero]
```

All code cells are `zero`/`one`, so during simulation:
- the **head** is the unique `mark` cell (placed just left of the head's code);
- the **separator** before the choice region is the unique `blank` cell.

`code` agrees with `encCell` on `zero`/`one`, so the doubled input `dbl input`
already *is* the code of the input symbols, and the `walkRightToSep` scanner
(homogeneous-pair) is reused inside the decode gadget.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

/-- The 2-bit code of a simulated symbol (cells are always `zero`/`one`). -/
def code : Symbol → List Symbol
  | Symbol.zero  => [Symbol.zero, Symbol.zero]
  | Symbol.one   => [Symbol.one,  Symbol.one]
  | Symbol.blank => [Symbol.zero, Symbol.one]
  | Symbol.mark  => [Symbol.one,  Symbol.zero]

/-- The code never contains a `blank` (code cells are `zero`/`one`). -/
theorem code_ne_blank (s : Symbol) : Symbol.blank ∉ code s := by
  cases s <;> simp [code]

/-- The code never contains a `mark` (code cells are `zero`/`one`). -/
theorem code_ne_mark (s : Symbol) : Symbol.mark ∉ code s := by
  cases s <;> simp [code]

/-- Each code is exactly two cells. -/
theorem code_length (s : Symbol) : (code s).length = 2 := by
  cases s <;> rfl

/-- The code is injective. -/
theorem code_inj {s t : Symbol} (h : code s = code t) : s = t := by
  cases s <;> cases t <;> simp [code] at h ⊢

/-- On `zero`/`one`, the 2-bit code coincides with the homogeneous `encCell`
    (so `dbl input` is the code of the input). -/
theorem code_zero : code Symbol.zero = encCell Symbol.zero := rfl
theorem code_one  : code Symbol.one  = encCell Symbol.one  := rfl

/-- A concatenation of codes contains no `blank` — so a `blank` in the simulated
    region is unambiguously the separator. -/
theorem flatMap_code_ne_blank (ps : List Symbol) : Symbol.blank ∉ ps.flatMap code := by
  induction ps with
  | nil => simp
  | cons s ps ih =>
      intro h
      rw [List.flatMap_cons, List.mem_append] at h
      rcases h with h | h
      · exact code_ne_blank s h
      · exact ih h

/-- A concatenation of codes contains no `mark` — so a `mark` in the simulated
    region is unambiguously the head flag. -/
theorem flatMap_code_ne_mark (ps : List Symbol) : Symbol.mark ∉ ps.flatMap code := by
  induction ps with
  | nil => simp
  | cons s ps ih =>
      intro h
      rw [List.flatMap_cons, List.mem_append] at h
      rcases h with h | h
      · exact code_ne_mark s h
      · exact ih h

/-- The doubled input read as symbols is the concatenated code of the input
    symbols (input symbols are `zero`/`one`, where `code = encCell`). -/
theorem dbl_eq_flatMap_code (l : BitString) :
    (dbl l).map bitToSymbol = (l.map bitToSymbol).flatMap code := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      show bitToSymbol b :: bitToSymbol b :: (dbl bs).map bitToSymbol
         = (bitToSymbol b :: bs.map bitToSymbol).flatMap code
      rw [List.flatMap_cons, ih]
      -- code (bitToSymbol b) = [bitToSymbol b, bitToSymbol b] for b : Bool
      cases b <;> rfl

end PNP.Complexity
