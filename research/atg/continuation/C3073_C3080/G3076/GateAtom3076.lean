import Std
namespace G3076

def parity (v : Nat → Bool) : List Nat → Bool
  | [] => false
  | a::as => xor (v a) (parity v as)

theorem parity_append (v : Nat → Bool) (a b : List Nat) :
    parity v (a++b) = xor (parity v a) (parity v b) := by
  induction a with
  | nil => simp [parity]
  | cons x xs ih =>
    simp only [List.cons_append,parity,ih]
    cases v x <;> cases parity v xs <;> cases parity v b <;> decide

structure Aff where
  off : Bool
  atoms : List Nat

def Aff.val (a : Aff) (v : Nat→Bool) := xor a.off (parity v a.atoms)
def Aff.add (a b : Aff) : Aff := ⟨xor a.off b.off,a.atoms++b.atoms⟩
def Aff.neg (a : Aff) : Aff := ⟨!a.off,a.atoms⟩

theorem affine_xor (a b : Aff) (v : Nat→Bool) :
    (a.add b).val v = xor (a.val v) (b.val v) := by
  simp only [Aff.add,Aff.val,parity_append]
  cases a.off <;> cases b.off <;> cases parity v a.atoms <;> cases parity v b.atoms <;> decide

theorem affine_not (a : Aff) (v : Nat→Bool) :
    a.neg.val v = !(a.val v) := by
  simp only [Aff.neg,Aff.val]
  cases a.off <;> cases parity v a.atoms <;> decide

-- Actual recognized signed AND macro: the output is a XOR b.
theorem signed_xor_macro (a b : Bool) :
    (!(a && b) && !(!a && !b)) = xor a b := by
  cases a <;> cases b <;> decide

inductive Expr where
  | bit (n : Nat)
  | const (b : Bool)
  | neg (a : Expr)
  | sum (a b : Expr)
  | prod (name : Nat) (a b : Expr)

def eval (v : Nat→Bool) : Expr→Bool
  | .bit n => v n
  | .const b => b
  | .neg a => !(eval v a)
  | .sum a b => xor (eval v a) (eval v b)
  | .prod _ a b => eval v a && eval v b

def consistent (v : Nat→Bool) : Expr→Prop
  | .bit _ | .const _ => True
  | .neg a => consistent v a
  | .sum a b => consistent v a ∧ consistent v b
  | .prod n a b => consistent v a ∧ consistent v b ∧ v n = (eval v a && eval v b)

def linearize : Expr→Aff
  | .bit n => ⟨false,[n]⟩
  | .const b => ⟨b,[]⟩
  | .neg a => (linearize a).neg
  | .sum a b => (linearize a).add (linearize b)
  | .prod n _ _ => ⟨false,[n]⟩

theorem linearization_exact (v : Nat→Bool) (e : Expr) (h : consistent v e) :
    (linearize e).val v = eval v e := by
  induction e with
  | bit n => simp [linearize,Aff.val,parity,eval]
  | const b => simp [linearize,Aff.val,parity,eval]
  | neg a ih => rw [linearize,affine_not,ih h,eval]
  | sum a b ia ib => rw [linearize,affine_xor,ia h.1,ib h.2,eval]
  | prod n a b ia ib =>
    simp only [linearize,Aff.val,parity,Bool.xor_false,Bool.false_xor,eval]
    exact h.2.2

/-- Exact pivot adjustment for an actual linear equation on coefficient
    vectors. The new origin meets target and each repaired direction is in
    kernel. Basis-span reconstruction is the external Gaussian argument. -/
theorem pivot_adjust (f : Nat→Bool) (h : ∀ a b, f (a ^^^ b)=xor (f a) (f b))
    (p x : Nat) (hp:f p=true) (t:Bool) :
    f (if f x=t then x else x ^^^ p)=t := by
  by_cases hx:f x=t
  · simp [hx]
  · simp only [if_neg hx,h,hp]
    cases t <;> cases hh:f x <;> simp_all

theorem pivot_repaired_direction (f : Nat→Bool)
    (h : ∀ a b, f (a ^^^ b)=xor (f a) (f b))
    (p x : Nat) (hp:f p=true) :
    f (if f x then x ^^^ p else x)=false := by
  cases hx:f x <;> simp [hx,h,hp]

#print axioms pivot_adjust
#print axioms pivot_repaired_direction
#print axioms parity_append
#print axioms affine_xor
#print axioms affine_not
#print axioms signed_xor_macro
#print axioms linearization_exact
end G3076
