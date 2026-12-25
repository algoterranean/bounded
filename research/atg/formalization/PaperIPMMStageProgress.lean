import PaperIPMMQueryProgress

/-! Honest common query stage: reference graph H is any extension of
known E and selected union A. Queries do not depend on its unobserved
matching edges. An omitted candidate that fails joint consistency, or
fails BIP independence with the selected union in a joint completion,
acquires a genuine known edge if still consistent after the answers.
This isolates the local progress used by the maximal collection proof. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

theorem vertexQueries_invariant (H G : Graph N k) (E : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G) (v : Vertex N k) :
    vertexQueries H E v=vertexQueries G E v := by
  unfold vertexQueries
  rw [forwardBoundary_invariant H G E hH hG v,backwardBoundary_invariant H G E hH hG v]

theorem edgeQueries_invariant (H G : Graph N k) (E : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G) (e : Edge N k) :
    edgeQueries H E e=edgeQueries G E e := by
  unfold edgeQueries
  rw [vertexQueries_invariant H G E hH hG (source e),vertexQueries_invariant H G E hH hG (target e)]

theorem stageQueries_invariant (H G : Graph N k) (E A : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G) :
    stageQueries H E A=stageQueries G E A := by
  unfold stageQueries
  have he : edgeQueries H E=edgeQueries G E := funext (edgeQueries_invariant H G E hH hG)
  rw [he]

theorem hit_mono {Q P : Finset (VQuery N k)} (h:Q⊆P) (e : Edge N k) : Hit Q e→Hit P e := by
  rintro (h1|h1)
  · exact Or.inl (h h1)
  · exact Or.inr (h h1)

theorem stage_has_edgeQueries (H : Graph N k) (E A : Finset (Edge N k)) (e : Edge N k) (he:e∈A) :
    edgeQueries H E e⊆stageQueries H E A := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨e,he,hx⟩

/-- All selected unknown edges themselves are directly hit. -/
theorem stage_selected_progress (H G : Graph N k) (E A C : Finset (Edge N k)) (hA:A⊆edges H)
    (e : Edge N k) (he:e∈A) (hc:e∈C) (hn:e∉E)
    (hCons : Consistent (E∪answers G (stageQueries H E A)∪C)) : e∈answers G (stageQueries H E A) := by
  apply hit_survives G E _ C e hc _ hCons
  apply hit_mono (stage_has_edgeQueries H E A e he)
  exact Or.inl (unknown_queries H E e (hA he) hn).1

/-- Joint incompatibility of an otherwise consistent term with the
selected union forces a real new revealed edge in any still-consistent
candidate after the query stage. -/
theorem stage_conflict_progress (H G : Graph N k) (E A C : Finset (Edge N k))
    (hHA:(E∪A)⊆edges H) (hC:Consistent (E∪C)) (hbad:¬Consistent (E∪A∪C))
    (hCons : Consistent (E∪answers G (stageQueries H E A)∪C)) :
    ∃ f∈C,f∉E ∧ f∈answers G (stageQueries H E A) := by
  obtain ⟨e,he,f,hf,he',hf',hc⟩:=conflict_unknown E A C (extended_consistent H _ hHA) hC hbad
  refine ⟨f,hf,hf',?_⟩
  apply hit_survives G E _ C f hf _ hCons
  apply hit_mono (stage_has_edgeQueries H E A e he)
  exact cross_conflict_hit H E e f (hHA (Finset.mem_union_right _ he)) he' hc

/-- In an actual joint completion K, a linked or shared unknown pair
between selected and omitted terms is hit, irrespective of which
reference completion H was used to compute the query stage. -/
theorem stage_linked_progress (H G K : Graph N k) (E A C : Finset (Edge N k))
    (hH:E⊆edges H) (hK:(E∪A∪C)⊆edges K)
    (e f : Edge N k) (he:e∈A) (hf:f∈C) (he':e∉E) (hf':f∉E)
    (hl:label K e=label K f)
    (hlink:(e.layer.val≤f.layer.val ∧ BetweenKnown K E e f) ∨ (f.layer.val≤e.layer.val ∧ BetweenKnown K E f e))
    (hCons:Consistent (E∪answers G (stageQueries H E A)∪C)) : f∈answers G (stageQueries H E A) := by
  have hE : E⊆edges K:=fun x hx=>hK (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hA : e∈edges K:=hK (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  have hC : f∈edges K:=hK (Finset.mem_union_right _ hf)
  apply hit_survives G E _ C f hf _ hCons
  rw [stageQueries_invariant H K E A hH hE]
  apply hit_mono (stage_has_edgeQueries K E A e he)
  rcases hlink with ⟨ho,h⟩|⟨ho,h⟩
  · exact linked_forward_hit K E e f hA hC he' hf' hl ho h
  · exact linked_backward_hit K E e f hA hC he' hf' hl.symm ho h

#print axioms vertexQueries_invariant
#print axioms edgeQueries_invariant
#print axioms stageQueries_invariant
#print axioms hit_mono
#print axioms stage_has_edgeQueries
#print axioms stage_selected_progress
#print axioms stage_conflict_progress
#print axioms stage_linked_progress
end
end PaperI.PMM
