import PaperII
import Frontier3174
namespace A3174
open ATG.PaperII

def clauseEdges (i : Nat) (c : List Literal) : List Edge :=
  c.map (fun l=>⟨l.zeroBasedName,i,l.positive⟩)

theorem old_literal_edge (a : Word) (l : Literal) (i : Nat)
    (h:l.zeroBasedName<a.length) :
    eval (fun j=>a.getD j false) ⟨l.zeroBasedName,i,l.positive⟩ = litTrue a l := by
  have he : a[l.zeroBasedName]?=some a[l.zeroBasedName] := List.getElem?_eq_getElem h
  simp [eval,litTrue,List.getD_eq_getElem?_getD,he]

theorem old_clause_edges (a : Word) (c : List Literal) (i : Nat)
    (h:∀ l∈c,l.zeroBasedName<a.length) :
    seen (clauseEdges i c) (fun j=>a.getD j false) i=c.any (litTrue a) := by
  induction c with
  | nil=>rfl
  | cons l ls ih =>
    simp only [clauseEdges,List.map_cons,seen,List.any_cons,beq_self_eq_true,Bool.true_and]
    rw [old_literal_edge a l i (h l (by simp))]
    exact congrArg (fun x=>litTrue a l || x) (ih (fun z hz=>h z (by simp [hz])))

#print axioms old_literal_edge
#print axioms old_clause_edges
end A3174
