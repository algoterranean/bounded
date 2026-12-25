import PaperIIIGraphKonigLists
import PaperIIIGraphHallSyntax
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def coverWidth (M : Model) (t : M.Num) := target M (nv M 1) t
def leftTag (M : Model) (u : M.Num) := vertex M (nv M 1) u M.zero
def rightTag (M : Model) (u : M.Num) := vertex M (nv M 1) u (nv M 1)

def Cover (M : Model) (t k : M.Num) (E C : M.Str) : Prop :=
  Ordered M (coverWidth M t) k C∧
  ∀ u v,strict M u t→strict M M.zero v→M.le v t→ row M (suc M t) u v E→
    Member M (coverWidth M t) k (leftTag M u) C∨Member M (coverWidth M t) k (rightTag M v) C

def tagWidthF (t : E) : E := targetF (succ zero) t
def leftTagF (u : E) : E := vertexF (succ zero) u zero
def rightTagF (u : E) : E := vertexF (succ zero) u (succ zero)

def coverSelectFormula : Formula :=
  (PaperI.NativeFormula.or
    (PaperI.NativeFormula.and (eq (free 1) (leftTagF (succ (free 0))))
      (memberF (tagWidthF (free 2)) (free 3) (leftTagF (succ (free 0))) 0))
    (PaperI.NativeFormula.and (eq (free 1) (rightTagF (succ (free 0))))
      (PaperI.NativeFormula.not (memberF (tagWidthF (free 2)) (free 3) (leftTagF (succ (free 0))) 0)))) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem left_tag_bound (t u : M.Num) (hu:M.le u t) : strict M (leftTag M u) (coverWidth M t) :=
  vertex_bound F B S _ _ _ _ hu (nv_strict F 0 2 (by decide))

theorem right_tag_bound (t u : M.Num) (hu:M.le u t) : strict M (rightTag M u) (coverWidth M t) :=
  vertex_bound F B S _ _ _ _ hu (nv_strict F 1 2 (by decide))

theorem tags_distinct (u v : M.Num) : leftTag M u≠rightTag M v := by
  intro he
  exact (F.B1 _).symm ((vertex_unique F B S _ _ _ _ _ (nv_strict F 0 2 (by decide))
    (nv_strict F 1 2 (by decide)) he).2)

theorem same_tag_left {u v : M.Num} (he:leftTag M u=leftTag M v) : u=v :=
  (vertex_unique F B S _ _ _ _ _ (nv_strict F 0 2 (by decide)) (nv_strict F 0 2 (by decide)) he).1

theorem same_tag_right {u v : M.Num} (he:rightTag M u=rightTag M v) : u=v :=
  (vertex_unique F B S _ _ _ _ _ (nv_strict F 1 2 (by decide)) (nv_strict F 1 2 (by decide)) he).1

theorem tag_order (u v r w : M.Num) (huv:strict M u v)
    (hr:strict M r (nv M 2)) : strict M (vertex M (nv M 1) u r) (vertex M (nv M 1) v w) :=
  strict_le_trans F B S _ _ _ (vertex_bound F B S _ u _ _ (le_refl F _) hr)
    (le_trans F B S _ _ _ (mul_mono F B S _ _ _ (suc_le_of_strict F _ _ huv)) (F.B8 _ _))

omit F B S in
theorem cover_select_sem (i r t k : M.Num) (C : M.Str) :
    Eval M (rectEnv i r (pairEnv t k)) (fun _=>C) coverSelectFormula↔
      (r=leftTag M (suc M i)∧Member M (coverWidth M t) k (leftTag M (suc M i)) C)∨
      (r=rightTag M (suc M i)∧¬Member M (coverWidth M t) k (leftTag M (suc M i)) C) := by
  simp only [coverSelectFormula,tagWidthF,leftTagF,rightTagF,memberF,Member,leftTag,rightTag,coverWidth,
    PaperI.NativeFormula.or,PaperI.NativeFormula.and,PaperI.NativeFormula.not,existsN,eq,lt,atRow,addr,bit,free,succ,one,zero,
    targetF,vertexF,target,vertex,nv,ATGPaperIIIModEntail.numValue,suc,row,strict,Eval,evalTerm,push,pairEnv,rectEnv,if_true,if_false,Nat.one_ne_zero,mul,add]
  grind

theorem cover_select_internal {t k d : M.Num} {E C : M.Str}
    (he:suc M d=t) (hC:Cover M t k E C)
    (hId:∀ u,strict M M.zero u→strict M u t→ row M (suc M t) u u E) :
    ∃ V : M.Str,Ordered M (coverWidth M t) d V∧
      OrderedIn M (coverWidth M t) d k V C∧
      ∀ i r,strict M i d→strict M r (coverWidth M t)→
      (row M (coverWidth M t) i r V↔
       (r=leftTag M (suc M i)∧Member M (coverWidth M t) k (leftTag M (suc M i)) C)∨
       (r=rightTag M (suc M i)∧¬Member M (coverWidth M t) k (leftTag M (suc M i)) C)) := by
  obtain ⟨V,hL,hRows⟩:=rect_emit F B S d (coverWidth M t) (pairEnv t k) (fun _=>C) coverSelectFormula
  have hEq : ∀ i r,strict M i d→strict M r (coverWidth M t)→
      (row M (coverWidth M t) i r V↔
       (r=leftTag M (suc M i)∧Member M (coverWidth M t) k (leftTag M (suc M i)) C)∨
       (r=rightTag M (suc M i)∧¬Member M (coverWidth M t) k (leftTag M (suc M i)) C)) :=
    fun i r hi hr=>(hRows _ _ hi hr).trans (cover_select_sem _ _ _ _ _)
  have hI : ∀ i,strict M i d→strict M (suc M i) t := by
    intro i hi
    rw [←he];exact (F.B11 _ _).mp (suc_le_of_strict F _ _ hi)
  refine ⟨V,⟨hL,?_,?_⟩,?_,hEq⟩
  · intro i hi
    have hLT:=left_tag_bound F B S _ _ (hI i hi).1
    have hRT:=right_tag_bound F B S _ _ (hI i hi).1
    by_cases hB:Member M (coverWidth M t) k (leftTag M (suc M i)) C
    · refine ⟨_,hLT,(hEq _ _ hi hLT).mpr (Or.inl ⟨rfl,hB⟩),?_⟩
      intro r hr hR
      rcases (hEq _ _ hi hr).mp hR with ⟨he',_⟩|⟨_,hN⟩
      · exact he'
      · exact False.elim (hN hB)
    · refine ⟨_,hRT,(hEq _ _ hi hRT).mpr (Or.inr ⟨rfl,hB⟩),?_⟩
      intro r hr hR
      rcases (hEq _ _ hi hr).mp hR with ⟨_,hN⟩|⟨he',_⟩
      · exact False.elim (hB hN)
      · exact he'
  · intro i j u v hi hj hij hu hv hU hV
    have hij':strict M (suc M i) (suc M j):=⟨suc_le_suc F _ _ hij.1,fun e=>hij.2 (F.B2 _ _ e)⟩
    rcases (hEq _ _ hi hu).mp hU with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      rcases (hEq _ _ hj hv).mp hV with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact tag_order F B S _ _ _ _ hij' (nv_strict F 0 2 (by decide))
    · exact tag_order F B S _ _ _ _ hij' (nv_strict F 0 2 (by decide))
    · exact tag_order F B S _ _ _ _ hij' (nv_strict F 1 2 (by decide))
    · exact tag_order F B S _ _ _ _ hij' (nv_strict F 1 2 (by decide))
  · intro r hr hR
    obtain ⟨i,hi,hR'⟩:=hR
    rcases (hEq _ _ hi hr).mp hR' with ⟨rfl,hM⟩|⟨rfl,hN⟩
    · exact hM
    · have hPos:strict M M.zero (suc M i):=⟨F.B9 _,(F.B1 _).symm⟩
      exact (hC.2 _ _ (hI i hi) hPos (hI i hi).1 (hId _ hPos (hI i hi))).resolve_left hN

#print axioms left_tag_bound
#print axioms right_tag_bound
#print axioms tags_distinct
#print axioms same_tag_left
#print axioms same_tag_right
#print axioms tag_order
#print axioms cover_select_sem
#print axioms cover_select_internal
end
end PaperIII.GraphCert
