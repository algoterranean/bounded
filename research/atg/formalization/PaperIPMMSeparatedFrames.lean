import PaperIPMMPartialCount
import Mathlib.Data.Fintype.CardEmbedding

/-! Count the exact separated-path completions in a labelled frame.
The p partial components prescribe injective vertex choices in each
occupied layer. Each component occurs at least once. Distinct complete
paths means distinct global labels. No independence of edge events is
assumed; the count is a sum over genuine injective label assignments. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

structure ComponentData (l p k : Nat) where
  occupied : Layer k→Finset (Fin p)
  point : (j : Layer k)→(occupied j) ↪ Fin l
  appears : ∀ c : Fin p,∃ j,c∈occupied j

variable {l p k : Nat}

abbrev Frames (l k : Nat) := Layer k→Equiv.Perm (Fin l)

abbrev Labels (l p : Nat) := Fin p ↪ Fin l

def localLabel (C : ComponentData l p k) (a : Labels l p) (j : Layer k) : (C.occupied j) ↪ Fin l :=
  (Function.Embedding.subtype _).trans a

def FrameOK (C : ComponentData l p k) (a : Labels l p) (f : Frames l k) : Prop :=
  ∀ j (c : C.occupied j),f j (a c.val)=C.point j c

def FrameFiber (C : ComponentData l p k) (a : Labels l p) := {f : Frames l k // FrameOK C a f}
instance (C : ComponentData l p k) (a : Labels l p) : Fintype (FrameFiber C a) := by unfold FrameFiber;infer_instance

def frameFiberEquiv (C : ComponentData l p k) (a : Labels l p) :
    FrameFiber C a ≃ ((j : Layer k)→PartialPerm (localLabel C a j) (C.point j)) where
  toFun f j:=⟨f.val j,fun c=>f.property j c⟩
  invFun g:=⟨fun j=>(g j).val,fun j c=>(g j).property c⟩
  left_inv f:=rfl
  right_inv g:=by funext j;rfl

theorem frameFiber_count (C : ComponentData l p k) (a : Labels l p) :
    Fintype.card (FrameFiber C a)=∏ j : Layer k,(l-(C.occupied j).card).factorial := by
  rw [Fintype.card_congr (frameFiberEquiv C a),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j hj
  rw [partial_perm_count,Fintype.card_coe]

def Separated (C : ComponentData l p k) := {f : Frames l k // ∃ a : Labels l p,FrameOK C a f}
instance (C : ComponentData l p k) : Fintype (Separated C) := by unfold Separated;infer_instance

theorem label_unique (C : ComponentData l p k) (f : Frames l k) (a b : Labels l p)
    (ha : FrameOK C a f) (hb : FrameOK C b f) : a=b := by
  apply Function.Embedding.ext
  intro c
  obtain ⟨j,hj⟩:=C.appears c
  exact (f j).injective ((ha j ⟨c,hj⟩).trans (hb j ⟨c,hj⟩).symm)

def separatedEquiv (C : ComponentData l p k) : (Σ a : Labels l p,FrameFiber C a) ≃ Separated C where
  toFun a:=⟨a.2.val,a.1,a.2.property⟩
  invFun f:=⟨Classical.choose f.property,⟨f.val,Classical.choose_spec f.property⟩⟩
  left_inv a:=by
    have h:=label_unique C a.2.val (Classical.choose (show ∃ b : Labels l p,FrameOK C b a.2.val from ⟨a.1,a.2.property⟩)) a.1
      (Classical.choose_spec (show ∃ b : Labels l p,FrameOK C b a.2.val from ⟨a.1,a.2.property⟩)) a.2.property
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (by
      change ∀ x : Frames l k,FrameOK C (Classical.choose (show ∃ b : Labels l p,FrameOK C b a.2.val from ⟨a.1,a.2.property⟩)) x ↔ FrameOK C a.1 x
      rw [h]; intro x; rfl)).mpr
    rfl
  right_inv f:=rfl

theorem separated_frame_count (C : ComponentData l p k) :
    Fintype.card (Separated C)=l.descFactorial p * ∏ j : Layer k,(l-(C.occupied j).card).factorial := by
  rw [←Fintype.card_congr (separatedEquiv C),Fintype.card_sigma]
  simp only [frameFiber_count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : Fintype.card (Labels l p)=l.descFactorial p := by
    unfold Labels
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [h]
  rfl

/-- Exact count of labelled frames in the denominator before forgetting
labels. Every independent layer is an ordinary permutation, not a graph
with repeated destinations. -/
theorem frames_count : Fintype.card (Frames l k)=l.factorial^(k+1) := by
  simp [Frames,Fintype.card_pi,Fintype.card_perm]

#print axioms frameFiber_count
#print axioms label_unique
#print axioms separated_frame_count
#print axioms frames_count
end
end PaperI.PMM
