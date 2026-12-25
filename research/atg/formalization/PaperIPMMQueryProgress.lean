import PaperIPMMKnownTransfer

/-! Exact local nonbad-stage query mechanics. Query both exposed
boundaries of known components touched by each selected unknown edge.
At most four queries per selected edge. A conflict, or linked unknown
edge from a different term, is necessarily hit; a surviving consistent
term then acquires that real newly queried edge. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

def optQuery (q : Option (VQuery N k)) : Finset (VQuery N k) := match q with
  | none=>∅ | some x=>{x}

theorem optQuery_card (q : Option (VQuery N k)) : (optQuery q).card≤1 := by cases q <;> simp [optQuery]

def vertexQueries (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : Finset (VQuery N k) :=
  optQuery (forwardBoundary H E v)∪optQuery (backwardBoundary H E v)

def edgeQueries (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) : Finset (VQuery N k) :=
  vertexQueries H E (source e)∪vertexQueries H E (target e)

def stageQueries (H : Graph N k) (E A : Finset (Edge N k)) : Finset (VQuery N k) := A.biUnion (edgeQueries H E)

theorem vertexQueries_card (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : (vertexQueries H E v).card≤2 := by
  unfold vertexQueries
  exact (Finset.card_union_le _ _).trans (by have h1:=optQuery_card (forwardBoundary H E v);have h2:=optQuery_card (backwardBoundary H E v);omega)

theorem edgeQueries_card (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) : (edgeQueries H E e).card≤4 := by
  unfold edgeQueries
  exact (Finset.card_union_le _ _).trans (by have h1:=vertexQueries_card H E (source e);have h2:=vertexQueries_card H E (target e);omega)

theorem stageQueries_card (H : Graph N k) (E A : Finset (Edge N k)) : (stageQueries H E A).card≤4*A.card := by
  unfold stageQueries
  have h := Finset.card_biUnion_le (s:=A) (t:=edgeQueries H E)
  have h' : ∑ e∈A,(edgeQueries H E e).card≤∑ _e∈A,4 := Finset.sum_le_sum (fun e _=>edgeQueries_card H E e)
  exact h.trans (h'.trans (by simp [Nat.mul_comm]))

def Hit (Q : Finset (VQuery N k)) (e : Edge N k) : Prop := .forward e.layer e.src∈Q ∨ .backward e.layer e.dst∈Q

theorem unknown_queries (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) (he:e∈edges H) (hn:e∉E) :
    VQuery.forward e.layer e.src∈edgeQueries H E e ∧ VQuery.backward e.layer e.dst∈edgeQueries H E e := by
  constructor
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [optQuery,unknown_source_query H E e he hn]))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [optQuery,unknown_target_query H E e he hn]))

theorem cross_conflict_hit (H : Graph N k) (E : Finset (Edge N k)) (e f : Edge N k)
    (he:e∈edges H) (hn:e∉E) (hc:Conflict e f) : Hit (edgeQueries H E e) f := by
  obtain ⟨hl,_,hs|hd⟩:=hc
  · exact Or.inl (by rw [←hl,←hs];exact (unknown_queries H E e he hn).1)
  · exact Or.inr (by rw [←hl,←hd];exact (unknown_queries H E e he hn).2)

/-- Ordered unknown edges linked through known edges. The selected edge's
right known component reaches exactly the other edge's left boundary. -/
theorem linked_forward_hit (H : Graph N k) (E : Finset (Edge N k)) (e f : Edge N k)
    (he:e∈edges H) (hf:f∈edges H) (hE:e∉E) (hF:f∉E)
    (hl:label H e=label H f) (ho:e.layer.val≤f.layer.val) (hc:BetweenKnown H E e f) : Hit (edgeQueries H E e) f := by
  by_cases hh:e.layer=f.layer
  · have h:=edge_unique H e f he hf hl hh
    subst f;exact Or.inl (unknown_queries H E e he hE).1
  · have ho' : e.layer.val<f.layer.val := by omega
    have hconn : KnownConnected H E (target e) (source f) := by
      refine ⟨(target_label H e he).trans (hl.trans (source_label H f).symm),?_⟩
      intro j h1 h2
      change min (e.layer.val+1) f.layer.val≤j.val at h1
      change j.val<max (e.layer.val+1) f.layer.val at h2
      rw [target_label H e he]
      exact hc j (by omega) (by omega)
    have hb:=forwardBoundary_agree H E (target e) (source f) hconn
    rw [unknown_source_query H E f hf hF] at hb
    exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [optQuery,hb])))

theorem linked_backward_hit (H : Graph N k) (E : Finset (Edge N k)) (e f : Edge N k)
    (he:e∈edges H) (hf:f∈edges H) (hE:e∉E) (hF:f∉E)
    (hl:label H f=label H e) (ho:f.layer.val≤e.layer.val) (hc:BetweenKnown H E f e) : Hit (edgeQueries H E e) f := by
  by_cases hh:e.layer=f.layer
  · have h:=edge_unique H e f he hf hl.symm hh
    subst f;exact Or.inl (unknown_queries H E e he hE).1
  · have ho' : f.layer.val<e.layer.val := by omega
    have hconn : KnownConnected H E (target f) (source e) := by
      refine ⟨(target_label H f hf).trans (hl.trans (source_label H e).symm),?_⟩
      intro j h1 h2
      change min (f.layer.val+1) e.layer.val≤j.val at h1
      change j.val<max (f.layer.val+1) e.layer.val at h2
      rw [target_label H f hf]
      exact hc j (by omega) (by omega)
    have hb:=backwardBoundary_agree H E (source e) (target f) (known_symm _ _ _ _ hconn)
    rw [unknown_target_query H E f hf hF] at hb
    exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [optQuery,hb])))

def answerEdge (G : Graph N k) : VQuery N k→Edge N k
  | .forward j v=>⟨j,v,G j v⟩
  | .backward j v=>⟨j,(G j).symm v,v⟩

def answers (G : Graph N k) (Q : Finset (VQuery N k)) : Finset (Edge N k) := Q.image (answerEdge G)

theorem answers_present (G : Graph N k) (Q : Finset (VQuery N k)) : answers G Q⊆edges G := by
  intro e he
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp he
  rw [mem_edges]
  cases x <;> simp [answerEdge,Present]

/-- If a term remains consistent after obtaining the genuine query
answers, any hit unknown edge of that term equals a revealed answer.
Either direction checks the required matching endpoint exactly. -/
theorem hit_survives (G : Graph N k) (E : Finset (Edge N k)) (Q : Finset (VQuery N k)) (C : Finset (Edge N k))
    (e : Edge N k) (he:e∈C) (hHit:Hit Q e) (hCons:Consistent (E∪answers G Q∪C)) : e∈answers G Q := by
  rcases hHit with h|h
  · let f:=answerEdge G (.forward e.layer e.src)
    have hf : f∈answers G Q:=Finset.mem_image.mpr ⟨_,h,rfl⟩
    have hc : ¬Conflict e f:=hCons e (Finset.mem_union_right _ he) f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
    have heq:e=f := by by_contra hn;exact hc ⟨rfl,hn,Or.inl rfl⟩
    exact heq.symm ▸ hf
  · let f:=answerEdge G (.backward e.layer e.dst)
    have hf : f∈answers G Q:=Finset.mem_image.mpr ⟨_,h,rfl⟩
    have hc : ¬Conflict e f:=hCons e (Finset.mem_union_right _ he) f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
    have heq:e=f := by by_contra hn;exact hc ⟨rfl,hn,Or.inr rfl⟩
    exact heq.symm ▸ hf

#print axioms optQuery_card
#print axioms vertexQueries_card
#print axioms edgeQueries_card
#print axioms stageQueries_card
#print axioms unknown_queries
#print axioms cross_conflict_hit
#print axioms linked_forward_hit
#print axioms linked_backward_hit
#print axioms answers_present
#print axioms hit_survives
end
end PaperI.PMM
