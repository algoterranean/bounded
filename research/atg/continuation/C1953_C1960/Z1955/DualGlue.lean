import Std
namespace Z1955
/-- A parent boundary frequency decomposes into child boundary coordinates:
    if a XOR b is outside, then a is b XOR that outside vector. -/
theorem child_boundary_decomp (a b : Nat) :
    (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

/-- Two representably equal decomposition values stay equal after
    adding the same continuation. -/
theorem same_continuation (a b t : Nat) (h : a = b) :
    a ^^^ t = b ^^^ t := congrArg (fun x => x ^^^ t) h

/-- Agreement on the common overlap ensures the F2 gluing formula
    is independent of which overlap correction was chosen. -/
theorem overlap_glue (fa fb da db : Bool) (h : da = db) :
    Bool.xor (Bool.xor fa da) (Bool.xor fb db) = Bool.xor fa fb := by
  subst db
  cases fa <;> cases fb <;> cases da <;> decide

/-- Falsifying all given literal forms fixes the complete local
    functional whenever their evaluations determine it. -/
theorem forbidden_unique {W A : Type} (ev : W → A)
    (injective : ∀ x y, ev x = ev y → x = y)
    (bad : A) (x y : W) (hx : ev x = bad) (hy : ev y = bad) : x = y :=
  injective x y (hx.trans hy.symm)

/-- A shared forbidden functional removes at most one available
    extension; positive count survives when more than one exists. -/
theorem subtract_one (n : Nat) (h : 1 < n) : 0 < n - 1 := by omega

/-- The Boolean validity condition is essential over a larger ring:
    residue 2 is not either Boolean value even modulo 4. -/
theorem Boolean_guard : (2 : Nat) % 4 ≠ 0 ∧ 2 % 4 ≠ 1 := by decide

#print axioms child_boundary_decomp
#print axioms same_continuation
#print axioms overlap_glue
#print axioms forbidden_unique
#print axioms subtract_one
#print axioms Boolean_guard
end Z1955
