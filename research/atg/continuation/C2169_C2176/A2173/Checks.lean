import Std
namespace A2173
def extend (v : Nat → Bool) (n : Nat) (x : Bool) : Nat → Bool :=
 fun i => if i = n then x else v i
theorem older_gate_unchanged (v : Nat → Bool) (i n : Nat) (x : Bool) (h : i < n) :
 extend v n x i = v i := by
 have hn : i ≠ n := Nat.ne_of_lt h
 simp [extend,hn]
theorem appended_gate_value (v : Nat → Bool) (n : Nat) (x : Bool) :
 extend v n x n = x := by simp [extend]
theorem hash_cons_add (a b : Bool) : Bool.xor a b = Bool.xor b a := by
 cases a <;> cases b <;> decide
theorem hash_cons_mul (a b : Bool) : (a && b) = (b && a) := by
 cases a <;> cases b <;> decide
theorem coefficient_zero_elimination (a : Bool) : Bool.xor a false = a := by
 cases a <;> decide
theorem coefficient_duplicate_elimination (a : Bool) : Bool.xor a a = false := by
 cases a <;> decide
#print axioms older_gate_unchanged
#print axioms appended_gate_value
#print axioms hash_cons_add
#print axioms hash_cons_mul
#print axioms coefficient_zero_elimination
#print axioms coefficient_duplicate_elimination
end A2173
