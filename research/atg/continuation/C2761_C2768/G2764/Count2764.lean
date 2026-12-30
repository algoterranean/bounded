import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
namespace ATG.G2764.Count

-- If a relation has at most one possible coordinate i after all others
-- fixed, its satisfying tuple set injects into the remaining coordinates.
-- Polynomial cancellation supplies this exact premise for every nonzero
-- coefficient tuple in Toeplitz dependence.
def restriction {R:Nat}{X:Type}(i:Fin R)(p:(Fin R→X)→Prop):
    {x:Fin R→X // p x}→({j:Fin R // j≠i}→X):=fun x j=>x.val j.val

theorem restriction_injective {R:Nat}{X:Type}(i:Fin R)(p:(Fin R→X)→Prop)
    (h:∀ x y,p x→p y→(∀ j≠i,x j=y j)→x i=y i):
    Function.Injective (restriction i p):=by
  intro x y hxy
  have hother:∀ j≠i,x.val j=y.val j:=fun j hj=>congrFun hxy ⟨j,hj⟩
  have hi:=h x.val y.val x.property y.property hother
  apply Subtype.ext;funext j
  by_cases hj:j=i
  · subst j;exact hi
  · exact hother j hj

theorem relation_count {R:Nat}{X:Type}[Fintype X](i:Fin R)(p:(Fin R→X)→Prop)
    [Fintype {x:Fin R→X // p x}]
    (h:∀ x y,p x→p y→(∀ j≠i,x j=y j)→x i=y i):
    Fintype.card {x:Fin R→X // p x}≤Fintype.card ({j:Fin R // j≠i}→X):=
  Fintype.card_le_of_injective _ (restriction_injective i p h)

#print axioms restriction_injective
#print axioms relation_count
end ATG.G2764.Count
