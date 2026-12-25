import PaperIIIGraphCertificateSyntax
import PaperIDFACycle
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000

def vertex (M : Model) (h j r : M.Num) : M.Num := M.add (M.mul j (suc M h)) r
def target (M : Model) (h n : M.Num) : M.Num := M.mul (suc M n) (suc M h)
def size (M : Model) (h n : M.Num) : M.Num := suc M (target M h n)

def ResidueStep (M : Model) (h j r v : M.Num) (X : M.Str) : Prop :=
  (M.bit j X∧CycleUp M h r v)∨(¬M.bit j X∧v=r)

def ResidueEdge (M : Model) (h n : M.Num) (X : M.Str) (u v : M.Num) : Prop :=
  ∃ j r,M.le j n∧strict M r (suc M h)∧u=vertex M h j r∧
    ((j=n∧v=target M h n)∨(strict M j n∧∃ w,strict M w (suc M h)∧
      v=vertex M h (suc M j) w∧ResidueStep M h j r w X))

def LayerRelation (M : Model) (h n : M.Num) (X : M.Str) (u v : M.Num) (b : Bool) : Prop :=
  if b then ResidueEdge M h n X u v∨ResidueEdge M h n X v u else ResidueEdge M h n X u v

def vertexF (h j r : E) : E := addr (succ h) j r
def targetF (h n : E) : E := mul (succ n) (succ h)
def residueStepF (h j r v : E) : P :=
  PaperI.NativeFormula.or (PaperI.NativeFormula.and (bit j 0) (cycleUpF h r v))
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit j 0)) (eq v r))

def residueEdgeF (h n u v : E) : P :=
  existsN n fun j=>existsN h fun r=>
    PaperI.NativeFormula.and (eq u (vertexF h j r))
      (PaperI.NativeFormula.or (PaperI.NativeFormula.and (eq j n) (eq v (targetF h n)))
        (PaperI.NativeFormula.and (lt j n) (existsN h fun w=>
          PaperI.NativeFormula.and (eq v (vertexF h (succ j) w)) (residueStepF h j r w))))

def layerRelationFormula (b : Bool) : Formula :=
  (if b then PaperI.NativeFormula.or (residueEdgeF (free 2) (free 3) (free 0) (free 1))
    (residueEdgeF (free 2) (free 3) (free 1) (free 0))
   else residueEdgeF (free 2) (free 3) (free 0) (free 1)) 0

theorem residue_edge_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s (residueEdgeF (free 2) (free 3) (free 0) (free 1) 0)↔
    ∃ j r,M.le j (n 3)∧M.le r (n 2)∧n 0=vertex M (n 2) j r∧
      ((j=n 3∧n 1=target M (n 2) (n 3))∨(strict M j (n 3)∧
        ∃ w,M.le w (n 2)∧n 1=vertex M (n 2) (suc M j) w∧ResidueStep M (n 2) j r w (s 0))) := by
  simp only [residueEdgeF,residueStepF,cycleUpF,ResidueStep,CycleUp,vertexF,targetF,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,existsN,free,eq,lt,le,bit,addr,add,mul,succ,one,zero,
    Eval,evalTerm,push,vertex,target,suc,strict]
  constructor
  · rintro ⟨j,hj,r,hr,he,H⟩
    exact ⟨j,r,hj,hr,he,H⟩
  · rintro ⟨j,r,hj,hr,he,H⟩
    exact ⟨j,hj,r,hr,he,H⟩

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem residue_edge_exact (h n u v : M.Num) (X : M.Str) :
    Eval M (rectEnv u v (pairEnv h n)) (fun _=>X) (residueEdgeF (free 2) (free 3) (free 0) (free 1) 0)↔
      ResidueEdge M h n X u v := by
  rw [residue_edge_sem]
  change _↔ResidueEdge M h n X u v
  constructor
  · rintro ⟨j,r,hj,hr,he,H⟩
    refine ⟨j,r,hj,(F.B11 _ _).mp hr,he,?_⟩
    rcases H with H|⟨hj',w,hw,he',hS⟩
    · exact Or.inl H
    · exact Or.inr ⟨hj',w,(F.B11 _ _).mp hw,he',hS⟩
  · rintro ⟨j,r,hj,hr,he,H⟩
    refine ⟨j,r,hj,(F.B11 _ _).mpr hr,he,?_⟩
    rcases H with H|⟨hj',w,hw,he',hS⟩
    · exact Or.inl H
    · exact Or.inr ⟨hj',w,(F.B11 _ _).mpr hw,he',hS⟩

theorem layer_relation_sem (h n u v : M.Num) (X : M.Str) (b : Bool) :
    Eval M (rectEnv u v (pairEnv h n)) (fun _=>X) (layerRelationFormula b)↔LayerRelation M h n X u v b := by
  cases b
  · exact residue_edge_exact F B S h n u v X
  · change (Eval M (rectEnv u v (pairEnv h n)) (fun _=>X) (residueEdgeF (free 2) (free 3) (free 0) (free 1) 0)∨
      Eval M (rectEnv v u (pairEnv h n)) (fun _=>X) (residueEdgeF (free 2) (free 3) (free 0) (free 1) 0))↔_
    rw [residue_edge_exact F B S,residue_edge_exact F B S]
    rfl

theorem vertex_bound (h n j r : M.Num) (hj:M.le j n) (hr:strict M r (suc M h)) :
    strict M (vertex M h j r) (target M h n) :=
  rect_inside_general F B S _ _ _ _ hj hr

theorem vertex_size_bound (h n j r : M.Num) (hj:M.le j n) (hr:strict M r (suc M h)) :
    strict M (vertex M h j r) (size M h n) :=
  (F.B11 _ _).mp (vertex_bound F B S h n j r hj hr).1

theorem vertex_unique (h j r k v : M.Num) (hr:strict M r (suc M h)) (hv:strict M v (suc M h))
    (he:vertex M h j r=vertex M h k v) : j=k∧r=v :=
  rect_unique_general F B S _ _ _ _ _ hr hv he

theorem vertex_cover (h n u : M.Num) (hu:strict M u (target M h n)) :
    ∃ j r,M.le j n∧strict M r (suc M h)∧u=vertex M h j r := by
  obtain ⟨j,r,hj,hr,he⟩:=rect_cover F B S (suc M n) (suc M h) u
    ⟨F.B9 _,(F.B1 _).symm⟩ hu
  exact ⟨j,r,(F.B11 _ _).mpr hj,hr,he⟩

theorem residue_edge_increases {h n u v : M.Num} {X : M.Str}
    (H:ResidueEdge M h n X u v) : strict M u v∧M.le v (target M h n) := by
  obtain ⟨j,r,hj,hr,he,H⟩:=H
  rw [he]
  rcases H with ⟨_,rfl⟩|⟨hj',w,hw,hv,_⟩
  · exact ⟨vertex_bound F B S _ _ _ _ hj hr,le_refl F _⟩
  · rw [hv]
    have hNext:=suc_le_of_strict F _ _ hj'
    exact ⟨strict_le_trans F B S _ _ _ (vertex_bound F B S _ j _ _ (le_refl F _) hr) (F.B8 _ _),
      (vertex_bound F B S _ _ _ _ hNext hw).1⟩

theorem residue_step_total (h j r : M.Num) (X : M.Str) (hr:strict M r (suc M h)) :
    ∃ w,strict M w (suc M h)∧ResidueStep M h j r w X := by
  by_cases hX:M.bit j X
  · obtain ⟨w,hw,hW,_⟩:=cycleUp_total F B S h r ((F.B11 _ _).mpr hr)
    exact ⟨w,(F.B11 _ _).mp hw,Or.inl ⟨hX,hW⟩⟩
  · exact ⟨r,hr,Or.inr ⟨hX,rfl⟩⟩

theorem residue_outgoing (h n u : M.Num) (X : M.Str) (hu:strict M u (target M h n)) :
    ∃ v,strict M u v∧M.le v (target M h n)∧ResidueEdge M h n X u v := by
  obtain ⟨j,r,hj,hr,he⟩:=vertex_cover F B S h n u hu
  by_cases hjn:j=n
  · exact ⟨target M h n,hu,le_refl F _,⟨j,r,hj,hr,he,Or.inl ⟨hjn,rfl⟩⟩⟩
  · have hj':strict M j n := ⟨hj,hjn⟩
    obtain ⟨w,hw,hW⟩:=residue_step_total F B S h j r X hr
    have H:ResidueEdge M h n X u (vertex M h (suc M j) w) :=
      ⟨j,r,hj,hr,he,Or.inr ⟨hj',w,hw,rfl,hW⟩⟩
    have hI:=residue_edge_increases F B S H
    exact ⟨_,hI.1,hI.2,H⟩

theorem residue_edge_live {h n j r v : M.Num} {X : M.Str}
    (hj:strict M j n) (hr:strict M r (suc M h))
    (H:ResidueEdge M h n X (vertex M h j r) v) :
    ∃ w,strict M w (suc M h)∧v=vertex M h (suc M j) w∧ResidueStep M h j r w X := by
  obtain ⟨j',r',_,hr',he,H⟩:=H
  obtain ⟨h1,h2⟩:=vertex_unique F B S _ _ _ _ _ hr hr' he
  subst j';subst r'
  rcases H with ⟨h,_⟩|⟨_,h⟩
  · exact False.elim (hj.2 h)
  · exact h

theorem residue_predecessor_unique {h n u u' v : M.Num} {X : M.Str}
    (hv:strict M v (target M h n))
    (H:ResidueEdge M h n X u v) (K:ResidueEdge M h n X u' v) : u=u' := by
  obtain ⟨j,r,hj,hr,he,H⟩:=H
  obtain ⟨k,z,hk,hz,he',K⟩:=K
  rcases H with ⟨_,h⟩|⟨hj',w,hw,hwV,hStep⟩
  · exact False.elim (hv.2 h)
  rcases K with ⟨_,h⟩|⟨hk',v',hv',hvV,hStep'⟩
  · exact False.elim (hv.2 h)
  obtain ⟨hJ,hW⟩:=vertex_unique F B S _ _ _ _ _ hw hv' (hwV.symm.trans hvV)
  have hJK:=F.B2 _ _ hJ
  subst k;subst v'
  have hR:r=z := by
    rcases hStep with ⟨hB,hS⟩|⟨hB,hS⟩
    · rcases hStep' with ⟨_,hS'⟩|⟨hN,_⟩
      · obtain ⟨a,_,_,hU⟩:=cycleDown_total F B S h w ((F.B11 _ _).mpr hw)
        exact (hU r ((F.B11 _ _).mpr hr) hS).trans (hU z ((F.B11 _ _).mpr hz) hS').symm
      · exact False.elim (hN hB)
    · rcases hStep' with ⟨hB',_⟩|⟨_,hS'⟩
      · exact False.elim (hB hB')
      · exact hS.symm.trans hS'
  rw [he,he',hR]

theorem residue_graph (h n : M.Num) (X : M.Str) (b : Bool) :
    ∃ G : M.Str,GraphValid M (size M h n) M.zero (target M h n) G b∧
      ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
        (row M (size M h n) u v G↔LayerRelation M h n X u v b) := by
  obtain ⟨G,hL,hRows⟩:=rect_emit F B S (size M h n) (size M h n)
    (pairEnv h n) (fun _=>X) (layerRelationFormula b)
  have hEq : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v G↔LayerRelation M h n X u v b) := by
    intro u v hu hv
    rw [hRows _ _ hu hv,layer_relation_sem F B S]
  refine ⟨G,⟨⟨F.B9 _,(F.B1 _).symm⟩,(F.B11 _ _).mp (le_refl F _),hL,?_⟩,hEq⟩
  intro hb u v hu hv
  subst b
  rw [hEq _ _ hu hv,hEq _ _ hv hu]
  exact or_comm

#print axioms residue_edge_sem
#print axioms residue_edge_exact
#print axioms layer_relation_sem
#print axioms vertex_bound
#print axioms vertex_size_bound
#print axioms vertex_unique
#print axioms vertex_cover
#print axioms residue_edge_increases
#print axioms residue_step_total
#print axioms residue_outgoing
#print axioms residue_edge_live
#print axioms residue_predecessor_unique
#print axioms residue_graph
end
end PaperIII.GraphCert
