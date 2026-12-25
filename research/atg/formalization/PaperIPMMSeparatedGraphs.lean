import PaperIPMMSeparatedFrames

/-! Forget the arbitrary global labels of a frame. Each actual full
matching graph has exactly l! frame encodings, and separated prescribed
partial paths satisfy the same condition under any such frame. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {l p k : Nat}

def framesOf (B : Equiv.Perm (Fin l)) (G : Graph l k) : Frames l k :=
  fun j=>B.trans (frame G j.val)

def graphOf (f : Frames l k) : Graph l k := fun j=>(f j.castSucc).symm.trans (f j.succ)

theorem framesOf_zero (B : Equiv.Perm (Fin l)) (G : Graph l k) : framesOf B G 0=B := by
  simp [framesOf,frame]

theorem graphOf_frames (B : Equiv.Perm (Fin l)) (G : Graph l k) : graphOf (framesOf B G)=G := by
  funext j;apply Equiv.ext;intro v
  simp only [graphOf,framesOf,Equiv.trans_apply,Equiv.symm_trans_apply,Fin.val_castSucc,Fin.val_succ]
  rw [frame_step]
  simp

theorem framesOf_graph (f : Frames l k) : framesOf (f 0) (graphOf f)=f := by
  funext j
  induction j using Fin.induction with
  | zero=>exact framesOf_zero _ _
  | succ j ih=>
    apply Equiv.ext;intro v
    have h := congrArg (fun e : Equiv.Perm (Fin l)=>e v) ih
    change (frame (graphOf f) (j.val+1)) (f 0 v)=f j.succ v
    rw [frame_step]
    change graphOf f j (framesOf (f 0) (graphOf f) j.castSucc v)=_
    rw [ih]
    simp [graphOf]

def framesEquiv : (Equiv.Perm (Fin l) × Graph l k) ≃ Frames l k where
  toFun a:=framesOf a.1 a.2
  invFun f:=(f 0,graphOf f)
  left_inv a:=Prod.ext (framesOf_zero _ _) (graphOf_frames _ _)
  right_inv:=framesOf_graph

def NormalSeparated (C : ComponentData l p k) :=
  {G : Graph l k // ∃ a : Labels l p,FrameOK C a (framesOf (Equiv.refl _) G)}
instance (C : ComponentData l p k) : Fintype (NormalSeparated C) := by unfold NormalSeparated;infer_instance

theorem frame_label_equiv (C : ComponentData l p k) (B : Equiv.Perm (Fin l)) (G : Graph l k) :
    (∃ a : Labels l p,FrameOK C a (framesOf B G))↔
    ∃ a : Labels l p,FrameOK C a (framesOf (Equiv.refl _) G) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.trans B.toEmbedding,fun j c=>h j c⟩
  · rintro ⟨a,h⟩
    refine ⟨a.trans B.symm.toEmbedding,fun j c=>?_⟩
    have he:=h j c
    simp [framesOf] at he ⊢
    exact he

def separatedGraphEquiv (C : ComponentData l p k) :
    (Equiv.Perm (Fin l) × NormalSeparated C) ≃ Separated C where
  toFun a:=⟨framesOf a.1 a.2.val,(frame_label_equiv C a.1 a.2.val).mpr a.2.property⟩
  invFun f:=⟨f.val 0,⟨graphOf f.val,(frame_label_equiv C (f.val 0) (graphOf f.val)).mp
    (by rw [framesOf_graph];exact f.property)⟩⟩
  left_inv a:=by
    apply Prod.ext
    · exact framesOf_zero _ _
    · apply Subtype.ext;exact graphOf_frames _ _
  right_inv f:=by apply Subtype.ext;exact framesOf_graph _

theorem separated_graph_count (C : ComponentData l p k) :
    l.factorial*Fintype.card (NormalSeparated C)=l.descFactorial p * ∏ j : Layer k,(l-(C.occupied j).card).factorial := by
  rw [←separated_frame_count C,←Fintype.card_congr (separatedGraphEquiv C),Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]

theorem graph_count : Fintype.card (Graph l k)=l.factorial^k := by
  simp [Graph,Fintype.card_pi,Fintype.card_perm]

/-- Cross-multiplied exact probability of distinct-path embedding,
without floating-point approximation or unstated independent events. -/
theorem separated_probability_identity (C : ComponentData l p k) :
    Fintype.card (NormalSeparated C)*Fintype.card (Frames l k)=
      (l.descFactorial p * ∏ j : Layer k,(l-(C.occupied j).card).factorial)*Fintype.card (Graph l k) := by
  rw [frames_count,graph_count,pow_succ,←separated_graph_count C]
  ac_rfl

#print axioms framesOf_zero
#print axioms graphOf_frames
#print axioms framesOf_graph
#print axioms frame_label_equiv
#print axioms separated_graph_count
#print axioms graph_count
#print axioms separated_probability_identity
end
end PaperI.PMM
