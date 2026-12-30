import PaperII
import Mathlib.Algebra.Polynomial.Roots
namespace A3062
open ATG.PaperII Polynomial
noncomputable section

def rootIndices (p:Polynomial Int):Finset Nat:=
  p.roots.toFinset.image Int.toNat

theorem root_index_card (p:Polynomial Int): (rootIndices p).card≤p.natDegree:=by
  exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))

theorem root_index_mem (p:Polynomial Int)(hp:p≠0)(m:Nat)(hm:p.eval (m:Int)=0):
    m∈rootIndices p:=by
  unfold rootIndices
  apply Finset.mem_image.mpr
  refine ⟨(m:Int),?_,by simp⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
  exact hm

/-- Explicit nonzero algebraic row certificates imply the actual old
    CountModulus, with no existential finiteness proof extraction. -/
theorem polynomial_count_modulus {W:Type}(V:W→W→Bool)(h:Nat→Nat→W)(g:Nat→W)(S:Nat→Prop)
    (P:Nat→Polynomial Int)(hn:∀ j,P j≠0)
    (hs:∀ j m,S m→V (g m) (h j m)=true→(P j).eval (m:Int)=0):
    CountModulus V h g S (fun j=>some (P j).natDegree):=by
  intro j _
  refine ⟨(P j).natDegree,rfl,(rootIndices (P j)).toList,?_,?_,?_⟩
  · exact Finset.nodup_toList _
  · rw [Finset.length_toList]
    exact root_index_card _
  · intro m hm hv
    rw [Finset.mem_toList]
    exact root_index_mem _ (hn j) _ (hs j m hm hv)

#print axioms root_index_card
#print axioms root_index_mem
#print axioms polynomial_count_modulus
end
end A3062
