import Std
namespace D2674

def parity : List Bool→Bool
  | []=>false
  | a::as=>Bool.xor a (parity as)

theorem parity_append (a b:List Bool):
    parity (a++b)=Bool.xor (parity a) (parity b):=by
  induction a with
  | nil=>simp only [List.nil_append,parity];cases parity b <;>rfl
  | cons x xs ih=>
    simp only [List.cons_append,parity,ih]
    cases x <;> cases parity xs <;> cases parity b <;> rfl

theorem doubled_cancel (a:List Bool):parity (a++a)=false:=by
  rw [parity_append]
  cases parity a <;> rfl

-- Recover a contiguous witness block's parity by its two
-- suffix-prefix boundaries. This is the actual reduction bit identity.
theorem boundary_xor (a b:List Bool):
    Bool.xor (parity (a++b)) (parity b)=parity a:=by
  rw [parity_append]
  cases parity a <;> cases parity b <;> rfl

#print axioms parity_append
#print axioms doubled_cancel
#print axioms boundary_xor
end D2674
