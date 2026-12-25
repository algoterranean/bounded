import PaperIDFARect

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBare
noncomputable section
set_option maxHeartbeats 3000000

def node (M : Model) (m t r : M.Num) : M.Num := suc M (M.add (M.mul t m) r)
def layerSize (M : Model) (m h : M.Num) : M.Num := suc M (M.mul (suc M h) m)

def LayerEdge (M : Model) (m h s : M.Num) (D0 D1 X : M.Str) (u v : M.Num) : Prop :=
  (u=M.zero∧v=node M m M.zero s)∨
  ∃ t r,M.le t h∧strict M r m∧u=node M m t r∧
    ((t=h∧v=u)∨(strict M t h∧∃ w,strict M w m∧v=node M m (suc M t) w∧
      ((M.bit t X∧row M m r w D1)∨(¬M.bit t X∧row M m r w D0))))

def nodeF (m t r : E) : E := succ (addr m t r)
def layerEdgeFormula : Formula :=
  let u:=free 0
  let v:=free 1
  let m:=free 2
  let h:=free 3
  let s:=free 4
  (NativeFormula.or (NativeFormula.and (eq u zero) (eq v (nodeF m zero s)))
    (existsN h fun t=>existsN m fun r=>
      NativeFormula.and (lt r m) (NativeFormula.and (eq u (nodeF m t r))
        (NativeFormula.or (NativeFormula.and (eq t h) (eq v u))
          (NativeFormula.and (lt t h)
            (existsN m fun w=>NativeFormula.and (lt w m)
              (NativeFormula.and (eq v (nodeF m (succ t) w))
                (NativeFormula.or (NativeFormula.and (bit t 2) (atRow m r w 1))
                  (NativeFormula.and (NativeFormula.not (bit t 2)) (atRow m r w 0)))))))))) 0

def layerEnv {M : Model} (m h s : M.Num) : NEnv M := fun i=>if i=0 then m else if i=1 then h else s
def layerStrings {M : Model} (D0 D1 X : M.Str) : SEnv M := fun i=>if i=0 then D0 else if i=1 then D1 else X

theorem layer_edge_sem (M : Model) (m h s u v : M.Num) (D0 D1 X : M.Str) :
    Eval M (rectEnv u v (layerEnv m h s)) (layerStrings D0 D1 X) layerEdgeFormula↔
      LayerEdge M m h s D0 D1 X u v := by
  simp only [layerEdgeFormula,LayerEdge,nodeF,addr,atRow,NativeFormula.and,NativeFormula.or,
    NativeFormula.not,free,eq,le,lt,existsN,bit,add,mul,zero,one,succ,
    Eval,evalTerm,push,rectEnv,layerEnv,layerStrings,if_true,if_false,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    node,row,strict,suc]
  constructor
  · rintro (H|⟨t,ht,r,hr,hr',he,H⟩)
    · exact Or.inl H
    · refine Or.inr ⟨t,r,ht,hr',he,?_⟩
      rcases H with H|⟨ht',w,hw,hw',he',H⟩
      · exact Or.inl H
      · exact Or.inr ⟨ht',w,hw',he',H⟩
  · rintro (H|⟨t,r,ht,hr,he,H⟩)
    · exact Or.inl H
    · refine Or.inr ⟨t,ht,r,hr.1,hr,he,?_⟩
      rcases H with H|⟨ht',w,hw',he',H⟩
      · exact Or.inl H
      · exact Or.inr ⟨ht',w,hw'.1,hw',he',H⟩

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem node_bound (m h t r : M.Num) (ht : M.le t h) (hr : strict M r m) :
    strict M (node M m t r) (layerSize M m h) := by
  unfold node layerSize
  have hh:=rect_inside_general F B S _ _ _ _ ht hr
  exact ⟨suc_le_suc F _ _ hh.1,fun h=>hh.2 (F.B2 _ _ h)⟩

theorem node_nonzero (m t r : M.Num) : node M m t r≠M.zero := F.B1 _

theorem node_unique (m t r u v : M.Num) (hr : strict M r m) (hv : strict M v m)
    (he : node M m t r=node M m u v) : t=u∧r=v :=
  rect_unique_general F B S _ _ _ _ _ hr hv (F.B2 _ _ he)

theorem node_cover (m h u : M.Num) (hm : strict M M.zero m)
    (hu : strict M u (layerSize M m h)) :
    u=M.zero∨∃ t r,M.le t h∧strict M r m∧u=node M m t r := by
  by_cases hz:u=M.zero
  · exact Or.inl hz
  · obtain ⟨v,_,hv⟩:=F.B12 u hz
    have hV : strict M v (M.mul (suc M h) m) := by
      have h:=hu
      rw [←hv] at h
      exact ⟨le_of_suc_le_suc F _ _ h.1,fun he=>h.2 (congrArg (suc M) he)⟩
    obtain ⟨t,r,ht,hr,he⟩:=rect_cover F B S _ _ _ hm hV
    exact Or.inr ⟨t,r,(F.B11 _ _).mpr ht,hr,by rw [←hv,he];rfl⟩

theorem layer_edge_total {m h s : M.Num} {D0 D1 A X : M.Str}
    (hv : Valid M m s D0 D1 A) (u : M.Num) (hu : strict M u (layerSize M m h)) :
    ∃ v,strict M v (layerSize M m h)∧LayerEdge M m h s D0 D1 X u v∧
      ∀ w,strict M w (layerSize M m h)→LayerEdge M m h s D0 D1 X u w→w=v := by
  classical
  rcases node_cover F B S m h u (positive_of_strict F B S s m hv.1) hu with rfl|⟨t,r,ht,hr,hEq⟩
  · refine ⟨node M m M.zero s,node_bound F B S _ _ _ _ (F.B9 _) hv.1,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro w _ h
    rcases h with ⟨_,h⟩|⟨t,r,_,_,h,_⟩
    · exact h
    · exact False.elim (F.B1 _ h.symm)
  · by_cases hEnd:t=h
    · refine ⟨u,hu,Or.inr ⟨t,r,ht,hr,hEq,Or.inl ⟨hEnd,rfl⟩⟩,?_⟩
      intro w _ he
      rcases he with ⟨hu0,_⟩|⟨t',r',ht',hr',he,hStep⟩
      · exact False.elim (F.B1 _ (hEq.symm.trans hu0))
      · obtain ⟨h1,h2⟩:=node_unique F B S _ _ _ _ _ hr hr' (hEq.symm.trans he)
        subst t';subst r'
        rcases hStep with ⟨_,h⟩|⟨hh,_⟩
        · exact h
        · exact False.elim (hh.2 hEnd)
    · have ht':strict M t h := ⟨ht,hEnd⟩
      let D:=if M.bit t X then D1 else D0
      have hD:OneHot M m r D := by
        by_cases he:M.bit t X
        · simpa [D,he] using (hv.2.2.2.2 r hr).2
        · simpa [D,he] using (hv.2.2.2.2 r hr).1
      obtain ⟨v,hv',hb,hUnique⟩:=hD
      have hB:(M.bit t X∧row M m r v D1)∨(¬M.bit t X∧row M m r v D0) := by
        by_cases he:M.bit t X
        · exact Or.inl ⟨he,by simpa [D,he] using hb⟩
        · exact Or.inr ⟨he,by simpa [D,he] using hb⟩
      refine ⟨node M m (suc M t) v,node_bound F B S _ _ _ _ (suc_le_of_strict F _ _ ht') hv',
        Or.inr ⟨t,r,ht,hr,hEq,Or.inr ⟨ht',v,hv',rfl,hB⟩⟩,?_⟩
      intro w _ he
      rcases he with ⟨hu0,_⟩|⟨t',r',ht'',hr',he,hStep⟩
      · exact False.elim (F.B1 _ (hEq.symm.trans hu0))
      · obtain ⟨h1,h2⟩:=node_unique F B S _ _ _ _ _ hr hr' (hEq.symm.trans he)
        subst t';subst r'
        rcases hStep with ⟨he,_⟩|⟨_,v',hv'',he,hB'⟩
        · exact False.elim (hEnd he)
        · have hBit : row M m r v' D := by
            rcases hB' with ⟨hh,hb'⟩|⟨hh,hb'⟩
            · simpa [D,hh] using hb'
            · simpa [D,hh] using hb'
          rw [he,hUnique _ hv'' hBit]

theorem layer_matrix {m h s : M.Num} {D0 D1 A X : M.Str}
    (hv : Valid M m s D0 D1 A) :
    ∃ E : M.Str,M.le (M.length E) (M.mul (layerSize M m h) (layerSize M m h))∧
      (∀ u,strict M u (layerSize M m h)→OneHot M (layerSize M m h) u E)∧
      ∀ u v,strict M u (layerSize M m h)→strict M v (layerSize M m h)→
        (row M (layerSize M m h) u v E↔LayerEdge M m h s D0 D1 X u v) := by
  obtain ⟨E,hL,hRows⟩:=rect_emit F B S (layerSize M m h) (layerSize M m h)
    (layerEnv m h s) (layerStrings D0 D1 X) layerEdgeFormula
  have hEq : ∀ u v,strict M u (layerSize M m h)→strict M v (layerSize M m h)→
      (row M (layerSize M m h) u v E↔LayerEdge M m h s D0 D1 X u v) := by
    intro u v hu hv';rw [hRows _ _ hu hv',layer_edge_sem]
  refine ⟨E,hL,?_,hEq⟩
  intro u hu
  obtain ⟨v,hv',hE,hU⟩:=layer_edge_total F B S (X:=X) hv u hu
  exact ⟨v,hv',(hEq _ _ hu hv').mpr hE,fun w hw hW=>hU w hw ((hEq _ _ hu hw).mp hW)⟩

#print axioms layer_edge_sem
#print axioms node_bound
#print axioms node_nonzero
#print axioms node_unique
#print axioms node_cover
#print axioms layer_edge_total
#print axioms layer_matrix
end
end PaperI.RelDFA
