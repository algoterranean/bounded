import PaperIIIGraphFlowValid
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem residue_successor_unique {h n u v w : M.Num} {X : M.Str}
    (H:ResidueEdge M h n X u v) (K:ResidueEdge M h n X u w) : v=w := by
  obtain ⟨j,r,hj,hr,he,H⟩:=H
  obtain ⟨k,z,hk,hz,he',K⟩:=K
  obtain ⟨hJ,hR⟩:=vertex_unique F B S _ _ _ _ _ hr hz (he.symm.trans he')
  subst k;subst z
  rcases H with ⟨hE,rfl⟩|⟨hj',a,ha,hA,hStep⟩
  · rcases K with ⟨_,rfl⟩|⟨hN,_⟩
    · rfl
    · exact False.elim (hN.2 hE)
  · rcases K with ⟨hE,_⟩|⟨_,b,hb,hB,hStep'⟩
    · exact False.elim (hj'.2 hE)
    · rw [hA,hB]
      have hab:a=b := by
        rcases hStep with ⟨hX,hS⟩|⟨hX,hS⟩ <;> rcases hStep' with ⟨hX',hS'⟩|⟨hX',hS'⟩
        · obtain ⟨v',_,_,hU⟩:=cycleUp_total F B S h r ((F.B11 _ _).mpr hr)
          exact (hU a ((F.B11 _ _).mpr ha) hS).trans (hU b ((F.B11 _ _).mpr hb) hS').symm
        · exact False.elim (hX' hX)
        · exact False.elim (hX hX')
        · exact hS.trans hS'.symm
      rw [hab]

theorem residue_source_no_incoming {h n u : M.Num} {X : M.Str} :
    ¬ResidueEdge M h n X u M.zero := by
  intro H
  have hLt:=(residue_edge_increases F B S H).1
  exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))

theorem residue_target_no_outgoing {h n v : M.Num} {X : M.Str} :
    ¬ResidueEdge M h n X (target M h n) v := by
  rintro ⟨j,r,hj,hr,he,_⟩
  exact (vertex_bound F B S _ _ _ _ hj hr).2 he.symm

theorem residue_graph_flow_valid {h n : M.Num} {X E : M.Str}
    (G:GraphValid M (size M h n) M.zero (target M h n) E false)
    (K:∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v E↔ResidueEdge M h n X u v)) :
    FlowGraphValid M (size M h n) M.zero (target M h n) E := by
  refine ⟨G,?_,?_,?_⟩
  · have H:=vertex_bound F B S h n M.zero M.zero (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩
    rw [vertex_zero F B S] at H
    exact H.2
  · intro u hu hE
    exact residue_source_no_incoming F B S ((K _ _ hu G.1).mp hE)
  · intro u hu hE
    exact residue_target_no_outgoing F B S ((K _ _ G.2.1 hu).mp hE)

theorem residue_into_layer {h n j r u : M.Num} {X : M.Str}
    (hj:M.le j n) (hr:strict M r (suc M h))
    (H:ResidueEdge M h n X u (vertex M h j r)) :
    ∃ i a,M.le i n∧suc M i=j∧strict M a (suc M h)∧u=vertex M h i a := by
  obtain ⟨i,a,hi,ha,he,H⟩:=H
  rcases H with ⟨_,hE⟩|⟨hi',w,hw,hW,_⟩
  · exact False.elim ((vertex_bound F B S _ _ _ _ hj hr).2 hE)
  · have hJ:=(vertex_unique F B S _ _ _ _ _ hr hw hW).1
    exact ⟨i,a,hi,hJ.symm,ha,he⟩

def flowActiveF (m u : E) (A : Nat) : P :=
  existsN m fun w=>PaperI.NativeFormula.and (lt w m) (atRow m u w A)

def layerFlowFormula : Formula :=
  (existsN (free 1) fun r=>PaperI.NativeFormula.and
    (flowActiveF (succ (targetF (free 1) (free 2))) (vertexF (free 1) (free 0) r) 0)
    (all (free 1) fun v=>imp
      (flowActiveF (succ (targetF (free 1) (free 2))) (vertexF (free 1) (free 0) v) 0) (eq v r))) 0

def LayerFlow (M : Model) (h n j : M.Num) (A : M.Str) : Prop :=
  ∃ r,M.le r h∧FlowActive M (size M h n) (vertex M h j r) A∧
    ∀ v,M.le v h→FlowActive M (size M h n) (vertex M h j v) A→v=r

theorem layer_flow_sem (M : Model) (h n j : M.Num) (A : M.Str) :
    Eval M (push j (pairEnv h n)) (fun _=>A) layerFlowFormula↔LayerFlow M h n j A := by
  simp only [layerFlowFormula,flowActiveF,LayerFlow,FlowActive,existsN,all,imp,
    PaperI.NativeFormula.and,lt,eq,atRow,addr,bit,free,succ,one,vertexF,targetF,add,mul,Eval,evalTerm,
    push,pairEnv,if_true,if_false,Nat.one_ne_zero,vertex,target,size,row,suc,strict]
  grind

variable {h n : M.Num} {X E A : M.Str}
variable (K:∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v E↔ResidueEdge M h n X u v))
variable (P:FlowSupport M (size M h n) M.zero (target M h n) E A)
include K P

theorem flow_edge_real {u v : M.Num} (hu:strict M u (size M h n)) (hv:strict M v (size M h n))
    (H:row M (size M h n) u v A) : ResidueEdge M h n X u v :=
  (K _ _ hu hv).mp (P.1 _ _ hu hv H)

theorem flow_layer_zero : LayerFlow M h n M.zero A := by
  refine ⟨M.zero,F.B9 _,?_,?_⟩
  · rw [vertex_zero F B S];exact P.2.1
  · intro v hv hV
    have hv':=(F.B11 _ _).mp hv
    have hVT:=vertex_bound F B S h n M.zero v (F.B9 _) hv'
    have hVsize:=vertex_size_bound F B S h n M.zero v (F.B9 _) hv'
    by_cases he:vertex M h M.zero v=M.zero
    · rw [←vertex_zero F B S h] at he
      exact (vertex_unique F B S _ _ _ _ _ hv' ⟨F.B9 _,(F.B1 _).symm⟩ he).2
    · obtain ⟨u,hu,hU⟩:=(P.2.2 _ hVsize he hVT.2).mp hV
      obtain ⟨i,a,hi,hI,ha,hE⟩:=residue_into_layer F B S (F.B9 _) hv' (flow_edge_real F B S K P hu hVsize hU)
      exact False.elim (F.B1 _ hI)

theorem flow_layer_step {j : M.Num} (hj:strict M j n) (H:LayerFlow M h n j A) :
    LayerFlow M h n (suc M j) A := by
  obtain ⟨r,hr,hR,hUni⟩:=H
  have hr':=(F.B11 _ _).mp hr
  have hu:=vertex_size_bound F B S h n j r hj.1 hr'
  obtain ⟨v,hv,hV⟩:=hR
  have hE:=flow_edge_real F B S K P hu hv hV
  obtain ⟨w,hw,he,hStep⟩:=residue_edge_live F B S hj hr' hE
  subst v
  have hj':=suc_le_of_strict F _ _ hj
  have hVT:=vertex_bound F B S h n (suc M j) w hj' hw
  have hV0:vertex M h (suc M j) w≠M.zero:=by
    intro he
    have hLt:=(residue_edge_increases F B S hE).1
    rw [he] at hLt
    exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))
  refine ⟨w,(F.B11 _ _).mpr hw,(P.2.2 _ hv hV0 hVT.2).mpr ⟨_,hu,hV⟩,?_⟩
  intro z hz hZ
  have hz':=(F.B11 _ _).mp hz
  have hZT:=vertex_bound F B S h n (suc M j) z hj' hz'
  have hZsize:=vertex_size_bound F B S h n (suc M j) z hj' hz'
  have hZ0:vertex M h (suc M j) z≠M.zero:=by
    intro he
    rw [←vertex_zero F B S h] at he
    exact F.B1 _ (vertex_unique F B S _ _ _ _ _ hz' ⟨F.B9 _,(F.B1 _).symm⟩ he).1
  obtain ⟨u,hu',hU⟩:=(P.2.2 _ hZsize hZ0 hZT.2).mp hZ
  have hE':=flow_edge_real F B S K P hu' hZsize hU
  obtain ⟨i,a,hi,hI,ha,he'⟩:=residue_into_layer F B S hj' hz' hE'
  have heI:=F.B2 _ _ hI
  subst i;subst u
  have heA:=hUni a ((F.B11 _ _).mpr ha) ⟨_,hZsize,hU⟩
  subst a
  exact (vertex_unique F B S _ _ _ _ _ hz' hw (residue_successor_unique F B S hE' hE)).2

theorem every_flow_layer {j : M.Num} (hj:M.le j n) : LayerFlow M h n j A := by
  apply (layer_flow_sem F B S _ _ _ _ _).mp
  apply bounded_induction F B layerFlowFormula (pairEnv h n) (fun _=>A) j
  · exact (layer_flow_sem F B S _ _ _ _ _).mpr (flow_layer_zero F B S K P)
  · intro i hi hIH
    exact (layer_flow_sem F B S _ _ _ _ _).mpr (flow_layer_step F B S K P (strict_le_trans F B S _ _ _ hi hj)
      ((layer_flow_sem F B S _ _ _ _ _).mp hIH))

#print axioms residue_successor_unique
#print axioms residue_source_no_incoming
#print axioms residue_target_no_outgoing
#print axioms residue_graph_flow_valid
#print axioms residue_into_layer
#print axioms layer_flow_sem
#print axioms flow_edge_real
#print axioms flow_layer_zero
#print axioms flow_layer_step
#print axioms every_flow_layer
end
end PaperIII.GraphCert
