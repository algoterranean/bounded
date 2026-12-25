import PaperIPMMEdges

/-! The uniform restriction's free part is literally an l-wide matching
graph after arbitrary fixed bijective relabeling in each layer. Both
physical edges and complete path labels are transported exactly. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k l : Nat}
variable (R : Restriction N k l)

def freeName (j : Layer k) : Fin l ≃ Free R j := Fintype.equivOfCardEq (by rw [Fintype.card_fin,free_card])

def relabelGraph (P : FreeGraph R) : Graph l k := fun j=>
  ((freeName R j.castSucc).trans (P j)).trans (freeName R j.succ).symm

def unlabelGraph (G : Graph l k) : FreeGraph R := fun j=>
  (((freeName R j.castSucc).symm.trans (G j)).trans (freeName R j.succ))

def relabelEquiv : FreeGraph R ≃ Graph l k where
  toFun:=relabelGraph R
  invFun:=unlabelGraph R
  left_inv P:=by funext j;apply Equiv.ext;intro v;simp [relabelGraph,unlabelGraph]
  right_inv G:=by funext j;apply Equiv.ext;intro v;simp [relabelGraph,unlabelGraph]

def completionGraphEquiv : Completion R ≃ Graph l k := (completionEquiv R).symm.trans (relabelEquiv R)

def residualGraph (G : Completion R) : Graph l k := completionGraphEquiv R G

theorem residual_step (G : Completion R) (j : Fin k) (v : Fin l) :
    G.val j ((freeName R j.castSucc v).val)=((freeName R j.succ) (residualGraph R G j v)).val := by
  unfold residualGraph completionGraphEquiv relabelEquiv
  change _=((freeName R j.succ) (relabelGraph R (freePart R G) j v)).val
  simp [relabelGraph,freePart]

theorem residual_frame (G : Completion R) (j : Layer k) (v : Fin l) :
    frame G.val j.val (freeName R 0 v).val=(freeName R j (frame (residualGraph R G) j.val v)).val := by
  induction j using Fin.induction with
  | zero=>rfl
  | succ j ih=>
    change frame G.val (j.val+1) (freeName R 0 v).val=(freeName R j.succ (frame (residualGraph R G) (j.val+1) v)).val
    rw [frame_step,frame_step]
    change G.val j (frame G.val j.val (freeName R 0 v).val)=
      (freeName R j.succ (residualGraph R G j (frame (residualGraph R G) j.val v))).val
    rw [show frame G.val j.val (freeName R 0 v).val=(freeName R j.castSucc (frame (residualGraph R G) j.val v)).val from ih]
    exact residual_step R G j _

def FreeEdge := {e : Edge N k // e.src∈R.live e.layer.castSucc ∧ e.dst∈R.live e.layer.succ}
instance : Fintype (FreeEdge R) := by unfold FreeEdge;infer_instance

def relabelEdge (e : FreeEdge R) : Edge l k :=
  ⟨e.val.layer,(freeName R e.val.layer.castSucc).symm ⟨e.val.src,e.property.1⟩,
    (freeName R e.val.layer.succ).symm ⟨e.val.dst,e.property.2⟩⟩

def unlabelEdge (e : Edge l k) : FreeEdge R :=
  ⟨⟨e.layer,(freeName R e.layer.castSucc e.src).val,(freeName R e.layer.succ e.dst).val⟩,
    (freeName R e.layer.castSucc e.src).property,(freeName R e.layer.succ e.dst).property⟩

def freeEdgeEquiv : FreeEdge R ≃ Edge l k where
  toFun:=relabelEdge R
  invFun:=unlabelEdge R
  left_inv e:=by
    apply Subtype.ext
    cases e with
    | mk e he=>cases e;simp [relabelEdge,unlabelEdge]
  right_inv e:=by cases e;simp [relabelEdge,unlabelEdge]

theorem free_edge_present (G : Completion R) (e : FreeEdge R) : Present G.val e.val↔Present (residualGraph R G) (relabelEdge R e) := by
  have h:=residual_step R G e.val.layer ((freeName R e.val.layer.castSucc).symm ⟨e.val.src,e.property.1⟩)
  rw [Equiv.apply_symm_apply] at h
  change G.val e.val.layer e.val.src=(freeName R e.val.layer.succ (residualGraph R G e.val.layer ((freeName R e.val.layer.castSucc).symm ⟨e.val.src,e.property.1⟩))).val at h
  unfold Present relabelEdge
  rw [h]
  constructor
  · intro he
    have hh : (freeName R e.val.layer.succ (residualGraph R G e.val.layer ((freeName R e.val.layer.castSucc).symm ⟨e.val.src,e.property.1⟩)))=⟨e.val.dst,e.property.2⟩ := Subtype.ext he
    exact ((freeName R e.val.layer.succ).apply_eq_iff_eq_symm_apply).mp hh
  · intro he
    rw [he,Equiv.apply_symm_apply]

theorem residual_label (G : Completion R) (e : FreeEdge R) :
    label G.val e.val=(freeName R 0 (label (residualGraph R G) (relabelEdge R e))).val := by
  apply (frame G.val e.val.layer.val).injective
  rw [label,Equiv.apply_symm_apply]
  have he := residual_frame R G e.val.layer.castSucc (label (residualGraph R G) (relabelEdge R e))
  change frame G.val e.val.layer.val (freeName R 0 (label (residualGraph R G) (relabelEdge R e))).val=_ at he
  rw [he]
  unfold label relabelEdge
  change e.val.src=(freeName R e.val.layer.castSucc (frame (residualGraph R G) e.val.layer.val ((frame (residualGraph R G) e.val.layer.val).symm ((freeName R e.val.layer.castSucc).symm ⟨e.val.src,e.property.1⟩)))).val
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem residual_label_eq (G : Completion R) (e f : FreeEdge R) :
    label G.val e.val=label G.val f.val↔label (residualGraph R G) (relabelEdge R e)=label (residualGraph R G) (relabelEdge R f) := by
  rw [residual_label R G e,residual_label R G f]
  constructor
  · intro h; exact (freeName R 0).injective (Subtype.ext h)
  · intro h;rw [h]

/-- Literal free-edge U is carried bijectively, not by collapsing
parallel edges or combining vertex coordinates. -/
def relabelU (U : Finset (FreeEdge R)) : Finset (Edge l k) := U.map (freeEdgeEquiv R).toEmbedding

theorem relabelU_card (U : Finset (FreeEdge R)) : (relabelU R U).card=U.card := by simp [relabelU]

theorem relabelU_present (G : Completion R) (U : Finset (FreeEdge R)) :
    (∀ e∈U,Present G.val e.val)↔relabelU R U⊆edges (residualGraph R G) := by
  constructor
  · intro h e he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp he
    exact (mem_edges _ _).mpr ((free_edge_present R G x).mp (h x hx))
  · intro h e he
    exact (free_edge_present R G e).mpr ((mem_edges _ _).mp (h (Finset.mem_map.mpr ⟨e,he,rfl⟩)))

#print axioms residual_step
#print axioms residual_frame
#print axioms free_edge_present
#print axioms residual_label
#print axioms residual_label_eq
#print axioms relabelU_card
#print axioms relabelU_present
end
end PaperI.PMM
