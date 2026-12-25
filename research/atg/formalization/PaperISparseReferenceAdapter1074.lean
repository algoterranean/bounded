import PaperISparseReference1074
import PaperISparsePair1073

namespace PaperI.SparseReference1074
open PaperI.Native SparseEnumeration1072 SparsePair1073
open ATG.PaperII Loader
noncomputable section
set_option maxHeartbeats 700000

theorem native_reference_pair (s:Nat):∃ R a,Reference s R a :=by
  obtain ⟨E,a,ha,hvalid,h⟩:=native_sparse_reference s
  have he:∃ R,machine E=some R:=by
    cases hp:machine E with
    | none=>change (machine E).isSome=true at hvalid;rw [hp] at hvalid;contradiction
    | some R=>exact ⟨R,rfl⟩
  obtain ⟨R,hp⟩:=he
  have hp':parseMarked .search (mark E)=some R:=hp
  have hR:Legal .search R:=PCMSearchDecode.parsed_legal hp'
  refine ⟨R,a,hR,ha,?_⟩
  intro F
  let T:=(F.length+2)^a
  have ht:= (h F).1
  have hv:= (h F).2
  change codeQ (machine E)≤(result E F T).state at ht
  change decide ((result E F T).state=codeQ (machine E))=D s F at hv
  unfold result at ht hv
  rw [hp] at ht hv
  change R.q≤finalState R F T at ht
  change decide (finalState R F T=R.q)=D s F at hv
  have hi:=ATG.PaperII.FairProducer.iterate_inv .search R F T T (serialize_exact _ _ hR)
  have hb:finalState R F T≤R.q+1:=hi.1
  change finalState R F T=if D s F then R.q else R.q+1
  cases hd:D s F <;> simp [hd] at hv ⊢ <;>omega

#print axioms native_reference_pair
end
end PaperI.SparseReference1074
