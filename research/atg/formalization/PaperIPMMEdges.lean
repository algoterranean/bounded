import PaperIPMMNativeLink
import PaperIPMMDoubleCount

/-! Fixed edge-literal domain, and exact label of each edge in a full
matching graph. A path label is its unique vertex in initial layer.
A restriction fixes precisely the graph edges on nonfree labels. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure Edge (N k : Nat) where
  layer : Fin k
  src : Fin N
  dst : Fin N
  deriving DecidableEq, Fintype

variable {N k l : Nat}

def Present (G : Graph N k) (e : Edge N k) : Prop := G e.layer e.src=e.dst

def edges (G : Graph N k) : Finset (Edge N k) := Finset.univ.filter (Present G)

theorem mem_edges (G : Graph N k) (e : Edge N k) : e∈edges G↔Present G e := by simp [edges]

def label (G : Graph N k) (e : Edge N k) : Fin N := (frame G e.layer.val).symm e.src

def edgeAt (G : Graph N k) (z : Fin N) (j : Fin k) : Edge N k :=
  ⟨j,frame G j.val z,G j (frame G j.val z)⟩

theorem edgeAt_present (G : Graph N k) (z : Fin N) (j : Fin k) : edgeAt G z j∈edges G := by
  rw [mem_edges];rfl

theorem edgeAt_label (G : Graph N k) (z : Fin N) (j : Fin k) : label G (edgeAt G z j)=z := by
  simp [label,edgeAt]

theorem edgeAt_recover (G : Graph N k) (e : Edge N k) (he : e∈edges G) : edgeAt G (label G e) e.layer=e := by
  rw [mem_edges] at he
  cases e
  simp [edgeAt,label,Present] at he ⊢
  exact he

theorem edge_unique (G : Graph N k) (e f : Edge N k) (he:e∈edges G) (hf:f∈edges G)
    (hl:label G e=label G f) (hj:e.layer=f.layer) : e=f := by
  rw [←edgeAt_recover G e he,←edgeAt_recover G f hf,hl,hj]

def fixedEdges (G : Graph N k) (S : Choice N l) : Finset (Edge N k) := (edges G).filter fun e=>label G e∉S.val

theorem fixedEdges_exact (G : Graph N k) (S : Choice N l) (e : Edge N k) :
    e∈fixedEdges G S↔e∈edges G ∧ e.src∉(restrictGraph G S).live e.layer.castSucc := by
  simp only [fixedEdges,Finset.mem_filter]
  unfold label restrictGraph propagated
  simp only [Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hP,h⟩
    refine ⟨hP,?_⟩
    intro he
    obtain ⟨z,hz,hf⟩:=he
    change (frame G e.layer.val) z=e.src at hf
    apply h
    rw [←hf,Equiv.symm_apply_apply]
    exact hz
  · rintro ⟨hP,h⟩
    refine ⟨hP,?_⟩
    intro he
    apply h
    exact ⟨_,he,Equiv.apply_symm_apply _ _⟩

def keptLayers (G : Graph N k) (T : Finset (Edge N k)) (z : Fin N) : Finset (Fin k) :=
  Finset.univ.filter fun j=>edgeAt G z j∈T

theorem keptLayers_exact (G : Graph N k) (T : Finset (Edge N k)) (e : Edge N k) (he:e∈edges G) :
    e.layer∈keptLayers G T (label G e)↔e∈T := by
  simp [keptLayers,edgeAt_recover G e he]

/-- Fixed edge plus path-byte deletion masks use the same actual labeled
paths in all k layers. A decoder given z and the retained layers does
not need the restriction or T to update its visible graph. -/
def deletePath (G : Graph N k) (V : Finset (Edge N k)) (z : Fin N) (keep : Finset (Fin k)) : Finset (Edge N k) :=
  V.filter fun e=>label G e≠z ∨ e.layer∈keep

def visible (G : Graph N k) (T : Finset (Edge N k)) (D : Finset (Fin N)) : Finset (Edge N k) :=
  (edges G).filter fun e=>label G e∉D ∨ e∈T

theorem visible_initial (G : Graph N k) (T : Finset (Edge N k)) : visible G T ∅=edges G := by simp [visible]

theorem visible_step (G : Graph N k) (T : Finset (Edge N k)) (D : Finset (Fin N)) (z : Fin N) :
    deletePath G (visible G T D) z (keptLayers G T z)=visible G T (insert z D) := by
  ext e
  simp only [deletePath,visible,Finset.mem_filter,Finset.mem_insert,not_or]
  by_cases he:e∈edges G
  · simp only [he,true_and]
    by_cases hz:label G e=z
    · have hk := keptLayers_exact G T e he
      rw [hz] at hk
      simp [hz,hk]
      tauto
    · simp [hz]
  · simp [he]

theorem visible_known (G : Graph N k) (S : Choice N l) (T : Finset (Edge N k)) (D : Finset (Fin N))
    (hD:D⊆S.val) (hT:T⊆edges G) : fixedEdges G S∪T⊆visible G T D := by
  intro e he
  simp only [Finset.mem_union,fixedEdges,Finset.mem_filter,visible] at he ⊢
  rcases he with ⟨he,h⟩|he
  · exact ⟨he,Or.inl (fun hh=>h (hD hh))⟩
  · exact ⟨hT he,Or.inr he⟩

#print axioms mem_edges
#print axioms edgeAt_present
#print axioms edgeAt_label
#print axioms edgeAt_recover
#print axioms edge_unique
#print axioms fixedEdges_exact
#print axioms keptLayers_exact
#print axioms visible_initial
#print axioms visible_step
#print axioms visible_known
end
end PaperI.PMM
