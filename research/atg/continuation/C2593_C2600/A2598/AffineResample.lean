import Std
namespace ATG.AffineResample2598

abbrev Word (n : Nat) := Fin n → Bool

def add {n : Nat} (x y : Word n) : Word n := fun i=>x i ^^ y i
def zero (n : Nat) : Word n := fun _=>false

theorem add_cancel {n : Nat} (x y : Word n) : add (add x y) y = x := by
  funext i
  change ((x i ^^ y i) ^^ y i)=x i
  cases x i <;> cases y i <;> decide

theorem add_zero {n : Nat} (x : Word n) : add x (zero n)=x := by
  funext i; change (x i ^^ false)=x i
  cases x i <;> decide

theorem add_self {n : Nat} (x : Word n) : add x x = zero n := by
  funext i; change (x i ^^ x i)=false
  cases x i <;> decide

def linear {n k : Nat} (A : Word n → Word k) : Prop :=
  ∀ x y, A (add x y)=add (A x) (A y)

def resample {n r : Nat} (L : Word r → Word n) (x : Word n) (δ : Word r) :=
  add x (L δ)

-- Explicit inverse uses only actual linear equation residual and lift.
def recover {n r : Nat} (A : Word n → Word r) (L : Word r → Word n)
    (b : Word r) (y : Word n) : Word n × Word r :=
  let δ := add (A y) b
  (add y (L δ),δ)

theorem recover_of_resample {n r : Nat} (A : Word n→Word r)
    (L : Word r→Word n) (lin : linear A) (right : ∀ d,A (L d)=d)
    (b : Word r) (x : Word n) (d : Word r) (hx:A x=b) :
    recover A L b (resample L x d) = (x,d) := by
  unfold recover resample
  rw [lin,hx,right]
  have hd : add (add b d) b=d := by
    funext i; change ((b i ^^ d i) ^^ b i)=d i
    cases b i <;> cases d i <;> decide
  rw [hd]
  change (add (add x (L d)) (L d),d)=(x,d)
  rw [add_cancel]

theorem recovered_in_event {n r : Nat} (A : Word n→Word r)
    (L : Word r→Word n) (lin : linear A) (right : ∀ d,A (L d)=d)
    (b : Word r) (y : Word n) : A (recover A L b y).1=b := by
  change A (add y (L (add (A y) b)))=b
  rw [lin,right]
  funext i; change ((A y) i ^^ ((A y) i ^^ b i))=b i
  cases (A y) i <;> cases b i <;> decide

theorem resample_of_recover {n r : Nat} (A : Word n→Word r)
    (L : Word r→Word n) (b : Word r) (y : Word n) :
    resample L (recover A L b y).1 (recover A L b y).2=y := by
  exact add_cancel _ _

theorem preserve_nonneighbor {n r k : Nat} (B : Word n→Word k)
    (L : Word r→Word n) (lin : linear B) (ann : ∀ d,B (L d)=zero k)
    (x : Word n) (d : Word r) : B (resample L x d)=B x := by
  unfold resample
  rw [lin,ann,add_zero]

-- A simultaneously right-inverse and annihilating correction is
-- impossible when a nonzero row functional of A factors through
-- the joint nonneighbor observation B.
theorem joint_obstruction {n r k : Nat} (A : Word n→Word r)
    (B : Word n→Word k) (L : Word r→Word n)
    (a : Word r→Bool) (b : Word k→Bool)
    (same : ∀ x,a (A x)=b (B x)) (right : ∀ d,A (L d)=d)
    (ann : ∀ d,B (L d)=zero k) (d : Word r) (nz : a d ≠ b (zero k)) : False := by
  apply nz
  simpa [right,ann] using same (L d)

#print axioms add_cancel
#print axioms add_zero
#print axioms add_self
#print axioms recover_of_resample
#print axioms recovered_in_event
#print axioms resample_of_recover
#print axioms preserve_nonneighbor
#print axioms joint_obstruction
end ATG.AffineResample2598
