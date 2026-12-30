import Std
namespace D2698
structure U3 where
 a : Nat
 b : Nat
 c : Nat

def mul (x y:U3):U3:=⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩

def cancel (P F:U3):U3:=
  let a:=F.a-P.a
  let b:=F.b-P.b
  ⟨a,b,F.c-P.c-P.a*b⟩

-- The prefix is known and complete product is its extension,
-- so these are exact natural subtractions, not a signed oracle.
theorem cancel_exact (P R:U3):cancel P (mul P R)=R:=by
  cases P;cases R
  simp [cancel,mul]
  omega

theorem cancel_fields (P R:U3):
    P.a≤(mul P R).a ∧ P.b≤(mul P R).b ∧
    P.c+P.a*R.b≤(mul P R).c:=by
  simp [mul]


#print axioms cancel_exact
#print axioms cancel_fields
end D2698
