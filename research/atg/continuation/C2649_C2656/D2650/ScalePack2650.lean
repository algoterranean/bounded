import Std
namespace D2650

def pack (B:Nat) : List Nat→Nat
  | []=>0
  | x::xs=>x+B*pack B xs

def scaleDigits (B a c:Nat) : List Nat→List Nat × Nat
  | []=>([],c)
  | x::xs=>
    let t:=a*x+c
    let sub:=scaleDigits B a (t/B) xs
    (t%B::sub.1,sub.2)

theorem scaleDigits_length (B a c:Nat) (xs:List Nat) :
    (scaleDigits B a c xs).1.length=xs.length := by
  induction xs generalizing c with
  | nil=>rfl
  | cons x xs ih=>simp [scaleDigits,ih]

theorem scaleDigits_pack (B a c:Nat) (xs:List Nat) :
    a*pack B xs+c =
      pack B (scaleDigits B a c xs).1 + B^xs.length*(scaleDigits B a c xs).2 := by
  induction xs generalizing c with
  | nil=>simp [pack,scaleDigits]
  | cons x xs ih=>
    let t:=a*x+c
    have ht:=Nat.mod_add_div t B
    have hs:=ih (t/B)
    change a*(x+B*pack B xs)+c =
      t%B+B*pack B (scaleDigits B a (t/B) xs).1+B^(xs.length+1)*(scaleDigits B a (t/B) xs).2
    rw [Nat.pow_succ, Nat.mul_comm (B^xs.length) B, Nat.mul_assoc]
    rw [Nat.add_assoc (t%B),← Nat.mul_add,←hs]
    rw [Nat.mul_add,Nat.mul_left_comm a B,Nat.mul_add]
    omega

theorem affine_pair_split (B L x y r s a b:Nat)
    (hx:x=B^L*r+s) :
    a*x+b*(B^L*r+y) = (a+b)*B^L*r+(a*s+b*y) := by
  rw [hx,Nat.mul_add,Nat.mul_add,Nat.add_mul]
  rw [Nat.add_mul,Nat.mul_assoc a,Nat.mul_assoc b]
  omega

#print axioms scaleDigits_length
#print axioms scaleDigits_pack
#print axioms affine_pair_split
end D2650
