import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import CyclicCore3203
namespace ATG.Cyclic3203

section
variable {R:Type*} [CommRing R] [CharP R 2]
-- The two dimension-three local multiplications use same five scalar
-- products but differ by the radical-square coefficient m1.
def trunc3 (x y : R×R×R) : R×R×R :=
  (x.1*y.1,x.1*y.2.1+x.2.1*y.1,x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)
def squarezero3 (x y : R×R×R) : R×R×R :=
  (x.1*y.1,x.1*y.2.1+x.2.1*y.1,x.1*y.2.2+x.2.2*y.1)

theorem squarezero_five (a b c x y z:R):
    let m0:=a*x; let m1:=b*y; let m2:=c*z
    let m01:=(a+b)*(x+y); let m02:=(a+c)*(x+z)
    (m0,m0+m1+m01,m0+m2+m02)=squarezero3 (a,b,c) (x,y,z) := by
  have h2:(2:R)=0:=CharP.cast_eq_zero R 2
  dsimp [squarezero3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · linear_combination (a*x+b*y)*h2
  · linear_combination (a*x+c*z)*h2

theorem radical_squarezero (b c y z:R): squarezero3 (0,b,c) (0,y,z)=(0,0,0) := by
  simp [squarezero3]
theorem radical_trunc_nonzero [Nontrivial R] : trunc3 ((0,1,0):R×R×R) (0,1,0) ≠ (0,0,0) := by
  simp [trunc3]

-- Exact Frobenius linearity at characteristic two for commuting
-- algebra elements (the matrix family is commutative under comp).
theorem frob_add (x y:R) (k:Nat): (x+y)^(2^k)=x^(2^k)+y^(2^k) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 k

end

-- Signed formulas show the same integer-coordinate collision over every
-- field, including odd characteristic.
theorem signed_five {R:Type*} [CommRing R] (a b c x y z:R) :
    let m0:=a*x;let m1:=b*y;let m2:=c*z
    let m01:=(a+b)*(x+y);let m02:=(a+c)*(x+z)
    (m0,m01-m0-m1,m02-m0-m2)=(a*x,a*y+b*x,a*z+c*x) ∧
    (m0,m01-m0-m1,m02-m0-m2+m1)=(a*x,a*y+b*x,a*z+b*y+c*x) := by
  dsimp
  constructor <;> refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
#print axioms signed_five
#print axioms squarezero_five
#print axioms radical_squarezero
#print axioms radical_trunc_nonzero
#print axioms frob_add
end ATG.Cyclic3203
