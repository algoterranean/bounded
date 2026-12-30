import Std
namespace A1676
-- The exact exponent tower induced by repeatedly squaring a base.
theorem rebase_lower (m i : Nat) :
    (m ^ (2^i))^2 = m ^ (2^(i+1)) := by
  rw [← Nat.pow_mul, Nat.pow_succ]
-- One upper-envelope step, with its degree multiplier made explicit.
theorem bound_step (n d j : Nat) :
    (n ^ (d^j))^d = n ^ (d^(j+1)) := by
  rw [← Nat.pow_mul, Nat.pow_succ]
-- The local signed NO branch cannot pass after a genuine new witness.
def pass (yes witness stored : Bool) : Bool :=
  if yes then stored else !witness
theorem old_no_new_witness (old new : Bool) (h : old = false)
    (same : new = old) (stored : Bool) :
    pass new true stored = false := by
  subst new
  subst old
  rfl
theorem same_code_no_incompatibility (old new : Bool)
    (h : old = false) (same : new = old) (stored : Bool)
    (w : pass new true stored = true) : False := by
  rw [old_no_new_witness old new h same stored] at w
  contradiction
#print axioms rebase_lower
#print axioms bound_step
#print axioms old_no_new_witness
#print axioms same_code_no_incompatibility
end A1676
