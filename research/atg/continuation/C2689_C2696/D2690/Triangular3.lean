import Mathlib.Tactic.Ring
namespace D2690
structure U3 where
  a : Nat
  b : Nat
  c : Nat

def mul (x y:U3):U3:=⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩

-- Exact weighted polynomial schema: a,b weight one, c weight two.
structure Poly3 where
  aa : Nat
  a0 : Nat
  bb : Nat
  b0 : Nat
  cc : Nat
  ab : Nat
  ca : Nat
  cb : Nat
  c0 : Nat

def eval (f:Poly3)(x:U3):U3:=
  ⟨f.aa*x.a+f.a0, f.bb*x.b+f.b0,
   f.cc*x.c+f.ab*x.a*x.b+f.ca*x.a+f.cb*x.b+f.c0⟩

def double:Poly3:=⟨2,0,2,0,2,1,0,0,0⟩

def pointwise (f g:Poly3):Poly3:=
  ⟨f.aa+g.aa,f.a0+g.a0,f.bb+g.bb,f.b0+g.b0,
   f.cc+g.cc,f.ab+g.ab+f.aa*g.bb,
   f.ca+g.ca+f.aa*g.b0,f.cb+g.cb+f.a0*g.bb,
   f.c0+g.c0+f.a0*g.b0⟩

def pull (f:Poly3)(t:U3):Poly3:=
  ⟨f.aa,f.a0+f.aa*t.a,f.bb,f.b0+f.bb*t.b,
   f.cc,f.ab,f.ca+f.cc*t.b+f.ab*t.b,
   f.cb+f.ab*t.a,
   f.c0+f.cc*t.c+f.ab*t.a*t.b+f.ca*t.a+f.cb*t.b⟩

theorem double_exact (x:U3):eval double x=mul x x:=by
  cases x
  simp only [eval,double,mul]
  congr 1 <;> ring

theorem pointwise_exact (f g:Poly3)(x:U3):
    eval (pointwise f g) x=mul (eval f x) (eval g x):=by
  cases x;cases f;cases g
  simp only [pointwise,eval,mul]
  congr 1 <;> ring

theorem pull_exact (f:Poly3)(t x:U3):
    eval (pull f t) x=eval f (mul x t):=by
  cases x;cases t;cases f
  simp only [pull,eval,mul]
  congr 1 <;> ring

def block (t0 t1:U3):Nat→U3→U3
  | 0,x=>mul x x
  | n+1,x=>mul (block t0 t1 n (mul x t1)) (block t0 t1 n (mul x t0))

-- Only nine coefficients for any block length, not a transformation
-- table of all possible (unbounded) numeric prefix states.
def compile (t0 t1:U3):Nat→Poly3
  | 0=>double
  | n+1=>pointwise (pull (compile t0 t1 n) t1) (pull (compile t0 t1 n) t0)

theorem compile_exact (t0 t1:U3)(n:Nat)(x:U3):
    eval (compile t0 t1 n) x=block t0 t1 n x:=by
  induction n generalizing x with
  | zero=>exact double_exact x
  | succ n ih=>simp only [compile,pointwise_exact,pull_exact,ih,block]

#print axioms double_exact
#print axioms pointwise_exact
#print axioms pull_exact
#print axioms compile_exact
end D2690
