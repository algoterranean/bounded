import PaperIIIGraphResidue
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def LinkRows (M : Model) (h n j r : M.Num) (X H : M.Str) : Prop :=
  j=M.zero∨∃ i k,M.le i j∧suc M i=j∧M.le k h∧
    row M (size M h n) i (vertex M h i k) H∧
    ResidueEdge M h n X (vertex M h i k) (vertex M h j r)

def PrefixInv (M : Model) (h n j : M.Num) (X H : M.Str) : Prop :=
  ∃ r,M.le r h∧row M (size M h n) j (vertex M h j r) H∧LinkRows M h n j r X H

def prefixInvFormula : Formula :=
  let j:=free 0
  let h:=free 1
  let n:=free 2
  let a:=succ (targetF h n)
  (existsN h fun r=>PaperI.NativeFormula.and (atRow a j (vertexF h j r) 1)
    (PaperI.NativeFormula.or (eq j zero)
      (existsN j fun i=>existsN h fun k=>PaperI.NativeFormula.and (eq (succ i) j)
        (PaperI.NativeFormula.and (atRow a i (vertexF h i k) 1)
          (residueEdgeF h n (vertexF h i k) (vertexF h j r)))))) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem prefix_inv_sem (j h n : M.Num) (X H : M.Str) :
    Eval M (push j (pairEnv h n)) (pairEnv X H) prefixInvFormula↔PrefixInv M h n j X H := by
  simp only [prefixInvFormula,PrefixInv,LinkRows,residueEdgeF,ResidueEdge,residueStepF,ResidueStep,cycleUpF,CycleUp,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,existsN,free,eq,lt,le,bit,atRow,addr,add,mul,succ,one,zero,
    vertexF,targetF,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,
    vertex,target,size,row,suc,strict]
  constructor
  · rintro ⟨r,hr,hR,hG|⟨i,hi,k,hk,he,hK,⟨j',hj',r',hr',hE,H'⟩⟩⟩
    · exact ⟨r,hr,hR,Or.inl hG⟩
    · refine ⟨r,hr,hR,Or.inr ⟨i,k,hi,he,hk,hK,j',r',hj',(F.B11 _ _).mp hr',hE,?_⟩⟩
      rcases H' with hh|⟨hLt,w,hw,hV,hS⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hLt,w,(F.B11 _ _).mp hw,hV,hS⟩
  · rintro ⟨r,hr,hR,hG|⟨i,k,hi,he,hk,hK,j',r',hj',hr',hE,H'⟩⟩
    · exact ⟨r,hr,hR,Or.inl hG⟩
    · refine ⟨r,hr,hR,Or.inr ⟨i,hi,k,hk,he,hK,j',hj',r',(F.B11 _ _).mpr hr',hE,?_⟩⟩
      rcases H' with hh|⟨hLt,w,hw,hV,hS⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hLt,w,(F.B11 _ _).mpr hw,hV,hS⟩

theorem vertex_zero (h : M.Num) : vertex M h M.zero M.zero=M.zero := by
  unfold vertex
  rw [zero_mul F B S,F.B3]

theorem no_layer_cut {h n : M.Num} {X G C : M.Str} {b : Bool}
    (E : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v G↔LayerRelation M h n X u v b)) :
    ¬ClosedCut M (size M h n) M.zero (target M h n) G C := by
  intro H
  have hLen0:M.length C≠M.zero := by
    intro he
    exact (F.L1 _ _ H.2.1).2 he.symm
  obtain ⟨u,hu,hU⟩:=F.B12 (M.length C) hLen0
  have hBit:=F.L2 u C hU
  have huSize:strict M u (size M h n) := strict_le_trans F B S _ _ _ (F.L1 _ _ hBit) H.1
  have huT: strict M u (target M h n) :=
    ⟨(F.B11 _ _).mpr huSize,fun he=>H.2.2.1 (he ▸ hBit)⟩
  obtain ⟨v,huv,hv,hE⟩:=residue_outgoing F B S h n u X huT
  have hvSize:strict M v (size M h n) := (F.B11 _ _).mp hv
  have hRel:LayerRelation M h n X u v b := by cases b;exact hE;exact Or.inl hE
  have hvB:=H.2.2.2 u v huSize hvSize hBit ((E _ _ huSize hvSize).mpr hRel)
  have hvLt:=F.L1 _ _ hvB
  rw [←hU] at hvLt
  have hVu: M.le v u := (F.B11 _ _).mpr hvLt
  exact huv.2 (F.B7 _ _ huv.1 hVu)

theorem path_forward_edge {h n l j r v : M.Num} {X G H : M.Str} {b : Bool}
    (E : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v G↔LayerRelation M h n X u v b))
    (P:SimplePath M (size M h n) M.zero (target M h n) l G H)
    (hj:strict M j n) (hjL:strict M j l) (hr:M.le r h)
    (hR:row M (size M h n) j (vertex M h j r) H) (hLink:LinkRows M h n j r X H)
    (hv:strict M v (size M h n)) (hV:row M (size M h n) (suc M j) v H) :
    ResidueEdge M h n X (vertex M h j r) v := by
  have hu:=vertex_size_bound F B S h n j r hj.1 ((F.B11 _ _).mp hr)
  have hTrans:=P.2.2.2.2.2.2 j _ v hjL hu hv hR hV
  have hRel:LayerRelation M h n X (vertex M h j r) v b := (E _ _ hu hv).mp hTrans
  cases b
  · exact hRel
  · rcases hRel with hF|hBack
    · exact hF
    · exfalso
      rcases hLink with he|⟨i,k,hi,he,hk,hK,hPrev⟩
      · subst j
        have hZero:strict M M.zero (size M h n) := ⟨F.B9 _,(F.B1 _).symm⟩
        have hEq:=oneHot_equal (P.2.2.2.2.1 _ (F.B9 _)) hu hZero hR P.2.2.1
        rw [hEq] at hBack
        have hLt:strict M v M.zero := (residue_edge_increases F B S hBack).1
        exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))
      · have hEq:=residue_predecessor_unique F B S
          (vertex_bound F B S h n j r hj.1 ((F.B11 _ _).mp hr)) hBack hPrev
        rw [hEq] at hV hv
        have hiL:=le_trans F B S _ _ _ hi hjL.1
        have hNext:=suc_le_of_strict F _ _ hjL
        have hS:=P.2.2.2.2.2.1 i (suc M j) _ hiL hNext hv hK hV
        have hiJ:strict M i j := ⟨hi,fun h=>neq_suc_self F i (h.trans he.symm)⟩
        exact (strict_le_trans F B S _ _ _ hiJ (F.B8 _ _)).2 hS

theorem path_prefix {h n l : M.Num} {X G H : M.Str} {b : Bool}
    (E : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v G↔LayerRelation M h n X u v b))
    (P:SimplePath M (size M h n) M.zero (target M h n) l G H) :
    ∀ j,M.le j n→M.le j l→PrefixInv M h n j X H := by
  intro j hj hjL
  apply (prefix_inv_sem F B S j h n X H).mp
  apply bounded_induction F B prefixInvFormula (pairEnv h n) (pairEnv X H) j
  · apply (prefix_inv_sem F B S M.zero h n X H).mpr
    refine ⟨M.zero,F.B9 _,?_,Or.inl rfl⟩
    rw [vertex_zero F B S];exact P.2.2.1
  · intro i hi hIH
    apply (prefix_inv_sem F B S (suc M i) h n X H).mpr
    have hin:=strict_le_trans F B S _ _ _ hi hj
    have hil:=strict_le_trans F B S _ _ _ hi hjL
    obtain ⟨r,hr,hR,hLink⟩:=(prefix_inv_sem F B S i h n X H).mp hIH
    obtain ⟨v,hv,hV,_⟩:=P.2.2.2.2.1 _ (suc_le_of_strict F _ _ hil)
    have hEdge:=path_forward_edge F B S E P hin hil hr hR hLink hv hV
    obtain ⟨w,hw,he,hS⟩:=residue_edge_live F B S hin ((F.B11 _ _).mp hr) hEdge
    rw [he] at hV hEdge
    exact ⟨w,(F.B11 _ _).mpr hw,hV,Or.inr ⟨i,r,F.B8 _ _,rfl,hr,hR,hEdge⟩⟩

theorem path_length_above {h n l : M.Num} {X G H : M.Str} {b : Bool}
    (E : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v G↔LayerRelation M h n X u v b))
    (P:SimplePath M (size M h n) M.zero (target M h n) l G H) : strict M n l := by
  by_cases hL:M.le l n
  · obtain ⟨r,hr,hR,_⟩:=path_prefix F B S E P l hL (le_refl F _)
    have hV:=vertex_bound F B S h n l r hL ((F.B11 _ _).mp hr)
    have hA:=vertex_size_bound F B S h n l r hL ((F.B11 _ _).mp hr)
    have hT:strict M (target M h n) (size M h n):=(F.B11 _ _).mp (le_refl F _)
    have he:=oneHot_equal (P.2.2.2.2.1 _ (le_refl F _)) hA hT hR P.2.2.2.1
    exact False.elim (hV.2 he)
  · exact ⟨(F.B10 _ _).resolve_left hL,fun he=>hL (he ▸ le_refl F _)⟩

#print axioms prefix_inv_sem
#print axioms vertex_zero
#print axioms no_layer_cut
#print axioms path_forward_edge
#print axioms path_prefix
#print axioms path_length_above
end
end PaperIII.GraphCert
