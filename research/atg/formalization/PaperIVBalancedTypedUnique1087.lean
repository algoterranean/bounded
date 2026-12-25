import PaperIVBalancedTypedSparse1087

/-! Every accepted standard typed source witness is the canonical
generated valuation, not merely consistent on selected output bits.
The fresh reserved coordinate is also forced zero; these are
parsimonious relational witnesses at the original-source stage. -/
namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0 ATGPaperIIIV0Arith
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1081 PaperIVBalanced1083 PaperIVBalanced1085

theorem source_index_exhaust {n k:Nat} (i:Nat) (hi:i≤sourceR n k) :
    i=sourceR n k ∨ ∃ v:Wire n k,codeWire v=i := by
  by_cases h0:i=0
  · exact Or.inr ⟨chart,h0.symm⟩
  by_cases h1:i≤n
  · let j:Fin n:=⟨i-1,by omega⟩
    exact Or.inr ⟨input j,by simp [codeWire,input,j];omega⟩
  by_cases h2:i≤n+k
  · let j:Fin k:=⟨i-(n+1),by omega⟩
    exact Or.inr ⟨wire j,by simp [codeWire,wire,j];omega⟩
  · exact Or.inl (by unfold sourceR at hi ⊢;omega)

theorem source_witness_spare {n k:Nat} (G:Program n k) (W:stdCanonical.Str)
    (h:GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor G) W) :
    readNat W (sourceR n k)=false := by
  rw [←source_binary_length G] at h
  obtain ⟨_,hr⟩:=(descriptor_witness _ _ (source_binary_bounded G) W).mp h
  exact ((source_binary_accepts G (readNat W)).mp hr).1

theorem source_witness_unique {n k:Nat} (G:Program n k) (W:stdCanonical.Str)
    (h:GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor G) W) :
    W=sourceVector G (readInput n W) := by
  let Z:=sourceVector G (readInput n W)
  have hZ:=sourceVector_layout G (readInput n W)
  apply Subtype.ext
  rw [actual_vector_word W h.1,actual_vector_word Z hZ]
  congr 1
  funext i
  change readNat W i.val=readNat Z i.val
  have hi:i.val≤sourceR n k:=Nat.le_of_lt_succ i.isLt
  rw [sourceVector_read G (readInput n W) i.val hi]
  rcases source_index_exhaust i.val hi with he|⟨v,he⟩
  · rw [he,source_witness_spare G W h,assignment_zero G]
  · rw [←he,source_witness_eval G W h,assignment_wire G]

/-- Source-certificate parsimoniousness with a prescribed current
state. This does not assert uniqueness of the final padded sparse
point: spare variables in the geometric target can still be free. -/
theorem typed_certificate_unique {n k l w:Nat} (L:LOC n k l w) (x:Fin n→Bool)
    (A B C:stdCanonical.Str)
    (hA:GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor L.N) A)
    (hB:GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) B)
    (hC:GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) C)
    (hc:CurrentLink n A B) (hn:CandidateLink L A C) (hx:readInput n A=x) :
    A=sourceVector L.N x ∧ B=sourceVector L.C x ∧ C=sourceVector L.C (L.next x) := by
  have hb:readInput n B=x:=((current_link_exact n A B hA.1.2.2 hB.1.2.2).mp hc).symm.trans hx
  have hc':readInput n C=L.next x:=((candidate_link_exact L A C hA hC.1.2.2).mp hn).trans (congrArg L.next hx)
  exact ⟨(source_witness_unique L.N A hA).trans (congrArg (sourceVector L.N) hx),
    (source_witness_unique L.C B hB).trans (congrArg (sourceVector L.C) hb),
    (source_witness_unique L.C C hC).trans (congrArg (sourceVector L.C) hc')⟩

end ATG.PaperIVBalanced1087
