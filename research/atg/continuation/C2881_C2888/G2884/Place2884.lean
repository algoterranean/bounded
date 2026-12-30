import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
namespace ATG.Place2884

inductive Tag | absent | pos | neg deriving DecidableEq

def booleanFactor : Tag → Bool → ℤ
  | .absent, _ => 1
  | .pos, false => 1
  | .pos, true => 0
  | .neg, false => 0
  | .neg, true => 1

def atMinus : Tag → ℤ
  | .absent => 1
  | .pos => 2
  | .neg => -1

theorem local_place (a : Tag) :
    2*booleanFactor a false + (-1)*booleanFactor a true = atMinus a := by
  cases a <;> decide

-- Recursive exact Boolean weighted contraction over independent coordinates.
def contract : List Tag → ℤ
  | [] => 1
  | a::xs => 2*booleanFactor a false*contract xs +
      (-1)*booleanFactor a true*contract xs

def evaluate : List Tag → ℤ
  | [] => 1
  | a::xs => atMinus a * evaluate xs

theorem tensor_place (xs : List Tag) : contract xs = evaluate xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [contract,evaluate,ih]
    rw [← add_mul,local_place]

-- The two disjoint copy weights yield low radix coefficient W^2.
theorem low_square (W H b : ℤ) (hb : 0<b) (hW : W^2<b) :
    (W^2+b*H)%b = W^2 := by
  rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
  exact Int.emod_eq_of_lt (sq_nonneg _) hW

-- The nonempty clone-block weight recursion gives effective activity.
def nonemptyWeight {R : Type*} [CommRing R] (l : R) : Nat → R
  | 0 => 0
  | n+1 => (1+l)*nonemptyWeight l n+l

theorem clone_weight {R : Type*} [CommRing R] (l : R) (n : Nat) :
    nonemptyWeight l n = (1+l)^n-1 := by
  induction n with
  | zero => simp [nonemptyWeight]
  | succ n ih =>
    rw [nonemptyWeight,ih,pow_succ]
    ring

#print axioms local_place
#print axioms tensor_place
#print axioms low_square
#print axioms clone_weight
end ATG.Place2884
