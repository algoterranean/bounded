import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
open scoped BigOperators
namespace ATG.Cover2646

def b2 (x:Bool):ZMod 2:=if x then 1 else 0

theorem agree_factor (x b:Bool):
  1+b2 x+b2 b=(if x=b then 1 else 0):=by
  cases x <;> cases b <;> decide

def mismatch {I : Type} [DecidableEq I]
    (S:Finset I)(x b:I→Bool):ZMod 2:=
  1+∏ i∈S,(1+b2 (x i)+b2 (b i))

theorem mismatch_zero_iff {I:Type} [DecidableEq I]
    (S:Finset I)(x b:I→Bool):
    mismatch S x b=0 ↔ ∀ i∈S,x i=b i:=by
  constructor
  · intro h i hi
    by_contra hne
    have hp:(∏ k∈S,(1+b2 (x k)+b2 (b k)))=0:=by
      apply Finset.prod_eq_zero hi
      rw [agree_factor,if_neg hne]
    rw [mismatch,hp,add_zero] at h
    exact one_ne_zero h
  · intro h
    have hp:(∏ k∈S,(1+b2 (x k)+b2 (b k)))=1:=by
      apply Finset.prod_eq_one
      intro k hk
      rw [agree_factor,if_pos (h k hk)]
    rw [mismatch,hp]
    decide

/-- A row selects exactly one local subset and the corresponding
degree-bounded mismatch polynomial must vanish. -/
theorem selected_mismatch {I J:Type} [DecidableEq I] [DecidableEq J]
    (menu:Finset J)(S:J→Finset I)(z:J→Bool)(x b:I→Bool)
    (j:J)(hj:j∈menu)(hz:z j=true)(hother:∀ k∈menu,k≠j→z k=false)
    (he:(∑ k∈menu,b2 (z k)*mismatch (S k) x b)=0):
    ∀ i∈S j,x i=b i:=by
  rw [Finset.sum_eq_single j] at he
  · simp only [hz,b2,if_true,one_mul] at he
    exact (mismatch_zero_iff (S j) x b).mp he
  · intro k hk hne
    simp [hother k hk hne,b2]
  · intro h
    exact False.elim (h hj)

/-- This is a functionality proof independent of satisfiability of
the label constraints: whenever every coordinate is covered by
a selected subset, any two solutions with that label agree. -/
theorem cover_functional {I J K:Type} [DecidableEq I] [DecidableEq J]
    (menu:K→Finset J)(S:K→J→Finset I)(z:K→J→Bool)(sel:K→J)
    (x b:I→Bool)
    (hm:∀ k,sel k∈menu k)(hz:∀ k,z k (sel k)=true)
    (ho:∀ k j,j∈menu k→j≠sel k→z k j=false)
    (he:∀ k,(∑ j∈menu k,b2 (z k j)*mismatch (S k j) x b)=0)
    (hcover:∀ i,∃ k,i∈S k (sel k)) : x=b:=by
  funext i
  obtain ⟨k,hi⟩:=hcover i
  exact selected_mismatch (menu k) (S k) (z k) x b (sel k)
    (hm k) (hz k) (ho k) (he k) i hi

theorem cover_collision {I J K:Type} [DecidableEq I] [DecidableEq J]
    (menu:K→Finset J)(S:K→J→Finset I)(z:K→J→Bool)(sel:K→J)
    (x x' b:I→Bool)
    (hm:∀ k,sel k∈menu k)(hz:∀ k,z k (sel k)=true)
    (ho:∀ k j,j∈menu k→j≠sel k→z k j=false)
    (he:∀ k,(∑ j∈menu k,b2 (z k j)*mismatch (S k j) x b)=0)
    (he':∀ k,(∑ j∈menu k,b2 (z k j)*mismatch (S k j) x' b)=0)
    (hcover:∀ i,∃ k,i∈S k (sel k)): x=x':=by
  exact (cover_functional menu S z sel x b hm hz ho he hcover).trans
    (cover_functional menu S z sel x' b hm hz ho he' hcover).symm

#print axioms agree_factor
#print axioms mismatch_zero_iff
#print axioms selected_mismatch
#print axioms cover_functional
#print axioms cover_collision
end ATG.Cover2646
