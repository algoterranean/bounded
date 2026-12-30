import Fiber2756
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.G2756.Affine
open scoped BigOperators
abbrev F := ZMod 2
abbrev Rows (m n:Nat):=Fin m→Fin n→F

-- Last coordinate of each point can be fixed 1 for affine instead of
-- linear hash. The input rows include the corresponding offset column.
def eval (P:Rows R n)(A:Rows m n):Rows m R:=fun i j=>∑ l, A i l*P j l

def evalHom (P:Rows R n):Rows m n→+Rows m R where
  toFun:=eval P
  map_zero':=by funext i j;simp [eval]
  map_add' A B:=by
    funext i j
    simp [eval,add_mul,Finset.sum_add_distrib]

-- A dual frame exists for any linearly independent augmented points;
-- this is the exact constructive evaluation right inverse using that frame.
def sectionOf (Q:Rows R n)(y:Rows m R):Rows m n:=fun i l=>∑ j,y i j*Q j l

theorem section_exact (P Q:Rows R n)
    (h:∀ a b:Fin R, (∑ l,Q a l*P b l)=if a=b then 1 else 0)(y:Rows m R):
    eval P (sectionOf Q y)=y := by
  funext i b
  unfold eval sectionOf
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,←Finset.mul_sum]
  simp [h]

theorem independent_surjective (P Q:Rows R n)
    (h:∀ a b:Fin R,(∑ l,Q a l*P b l)=if a=b then 1 else 0):
    Function.Surjective (eval P : Rows m n→Rows m R):=by
  intro y;exact ⟨sectionOf Q y,section_exact P Q h y⟩

#print axioms section_exact
#print axioms independent_surjective
end ATG.G2756.Affine
