import PaperIDFALayer
import PaperIIICNBarePow

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3000000

def FuncGraph (M : Model) (m : M.Num) (E : M.Str) : Prop :=
  strict M M.zero m∧M.le (M.length E) (M.mul m m)∧
    ∀ u,strict M u m→OneHot M m u E

def SinglePath (M : Model) : Prop :=
  ∀ m E,FuncGraph M m E→∃ H,RunI M m M.zero m E E H (fun _=>False)

def graphValidFull : FullFormula := .bounded
  ((NativeFormula.and (lt zero (free 0)) (NativeFormula.and (le (len 0) (mul (free 0) (free 0)))
    (all (free 0) fun u=>imp (lt u (free 0)) (oneHotF (free 0) u 0)))) 0)

def pathRecordFull : FullFormula := .bounded
  (runF (free 0) zero (free 0) 1 1 0 (fun _=>fun _=>.falsum) 0)

def SinglePathFormula : FullFormula := .allN (.allS (.implies graphValidFull (.someS pathRecordFull)))

theorem graph_valid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s graphValidFull↔FuncGraph M (n 0) (s 0) := by
  simp only [graphValidFull,Holds,FuncGraph,oneHotF,atRow,addr,free,len,lt,le,eq,bit,zero,
    NativeFormula.and,imp,all,existsN,add,mul,Eval,evalTerm,push,OneHot,row,strict]
  grind

theorem path_record_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s pathRecordFull↔RunI M (n 0) M.zero (n 0) (s 1) (s 1) (s 0) (fun _=>False) := by
  simp only [pathRecordFull,Holds,runF,oneHotF,atRow,addr,free,len,lt,le,eq,bit,
    NativeFormula.and,NativeFormula.not,imp,all,existsN,add,mul,succ,zero,one,Eval,evalTerm,push,
    RunI,OneHot,row,strict,suc]
  grind

theorem singlepath_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s SinglePathFormula↔SinglePath M := by
  simp only [SinglePathFormula,Holds,graph_valid_sem,path_record_sem,SinglePath,push]

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem run_implies_singlepath (R : RUN M) : SinglePath M := by
  intro m E hE
  obtain ⟨A,hA,_⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B .falsum
    (fun _=>M.zero) (fun _=>E) M.zero
  have hV:Valid M m M.zero E E A :=
    ⟨hE.1,hE.2.1,hE.2.1,le_trans F B S _ _ _ hA (F.B9 _),fun u hu=>⟨hE.2.2 u hu,hE.2.2 u hu⟩⟩
  obtain ⟨H,hH⟩:=R m M.zero E E A hV m A (le_trans F B S _ _ _ hA (F.B9 _))
  refine ⟨H,hH.1,hH.2.1,hH.2.2.1,?_⟩
  intro t ht u hu v hv hU hV
  have h:=hH.2.2.2 t ht u hu v hv hU hV
  refine ⟨False.elim,fun _=>?_⟩
  by_cases htB:M.bit t A
  · exact h.1 htB
  · exact h.2 htB

theorem layer_time_bound (m h : M.Num) (hm : strict M M.zero m) :
    M.le (suc M h) (layerSize M m h) := by
  have hm1:=one_le_positive F B S _ hm
  have h1:=mul_mono_left F B S M.one m (suc M h) hm1
  rw [mul_one F B S] at h1
  exact le_suc F _ _ h1

theorem layer_zero_edge {m h s : M.Num} {D0 D1 X : M.Str} {v : M.Num}
    (he : LayerEdge M m h s D0 D1 X M.zero v) : v=node M m M.zero s := by
  rcases he with ⟨_,he⟩|⟨t,r,_,_,he,_⟩
  · exact he
  · exact False.elim (F.B1 _ he.symm)

theorem layer_live_edge {m h s t r v : M.Num} {D0 D1 X : M.Str}
    (ht:strict M t h) (hr:strict M r m)
    (he : LayerEdge M m h s D0 D1 X (node M m t r) v) :
      ∃ w,strict M w m∧v=node M m (suc M t) w∧
      ((M.bit t X∧row M m r w D1)∨(¬M.bit t X∧row M m r w D0)) := by
  rcases he with ⟨hzero,_⟩|⟨t',r',ht',hr',he,hstep⟩
  · exact False.elim (F.B1 _ hzero)
  · obtain ⟨h1,h2⟩:=node_unique F B S _ _ _ _ _ hr hr' he
    subst t';subst r'
    rcases hstep with ⟨hEnd,_⟩|⟨_,hW⟩
    · exact False.elim (ht.2 hEnd)
    · exact hW

def layerPrefixFormula : Formula :=
  (existsN (free 1) fun r=>NativeFormula.and (lt r (free 1))
    (atRow (free 2) (succ (free 0)) (nodeF (free 1) (free 0) r) 0)) 0

omit F B S in
theorem layer_prefix_sem (M : Model) (t m N : M.Num) (K : M.Str) :
    Eval M (push t (pairEnv m N)) (fun _=>K) layerPrefixFormula↔
      ∃ r,strict M r m∧row M N (suc M t) (node M m t r) K := by
  simp only [layerPrefixFormula,existsN,free,lt,NativeFormula.and,atRow,addr,nodeF,add,mul,succ,one,bit,
    Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,node,suc,strict]
  grind

theorem layer_path_prefix {m h s : M.Num} {D0 D1 A X E K : M.Str}
    (hv : Valid M m s D0 D1 A)
    (hK : RunI M (layerSize M m h) M.zero (layerSize M m h) E E K (fun _=>False))
    (hE : ∀ u v,strict M u (layerSize M m h)→strict M v (layerSize M m h)→
      (row M (layerSize M m h) u v E↔LayerEdge M m h s D0 D1 X u v)) :
    ∀ t,M.le t h→∃ r,strict M r m∧row M (layerSize M m h) (suc M t) (node M m t r) K := by
  let N:=layerSize M m h
  have hN : strict M M.zero N := ⟨F.B9 _,(F.B1 _).symm⟩
  have hsH := layer_time_bound F B S m h (positive_of_strict F B S s m hv.1)
  have hOne : M.le (suc M M.zero) N := le_trans F B S _ _ _
    (suc_le_suc F _ _ (F.B9 _)) hsH
  intro t ht
  apply (layer_prefix_sem M t m N K).mp
  apply bounded_induction F B layerPrefixFormula (pairEnv m N) (fun _=>K) t
  · apply (layer_prefix_sem M M.zero m N K).mpr
    obtain ⟨v,hv',hV,_⟩:=hK.2.2.1 _ hOne
    have hTrans:=hK.2.2.2 M.zero hN M.zero hN v hv' hK.2.1 hV
    have hEdge:LayerEdge M m h s D0 D1 X M.zero v := (hE _ _ hN hv').mp (hTrans.2 (fun z=>z))
    rw [layer_zero_edge F B S hEdge] at hV
    exact ⟨s,hv.1,hV⟩
  · intro i hi hP
    apply (layer_prefix_sem M (suc M i) m N K).mpr
    have hih:strict M i h := strict_le_trans F B S _ _ _ hi ht
    obtain ⟨r,hr,hR⟩:=(layer_prefix_sem M i m N K).mp hP
    have hiN:strict M (suc M i) N := by
      apply strict_le_trans F B S _ _ _ _ hsH
      exact ⟨suc_le_suc F _ _ hih.1,fun he=>hih.2 (F.B2 _ _ he)⟩
    obtain ⟨v,hv',hV,_⟩:=hK.2.2.1 _ (suc_le_of_strict F _ _ hiN)
    have hrN := node_bound F B S m h i r hih.1 hr
    have hTrans:=hK.2.2.2 _ hiN _ hrN v hv' hR hV
    obtain ⟨w,hw,he,_⟩:=layer_live_edge F B S hih hr ((hE _ _ hrN hv').mp (hTrans.2 (fun z=>z)))
    rw [he] at hV
    exact ⟨w,hw,hV⟩

def layerProjectFormula : Formula := (atRow (free 3) (succ (free 0))
  (nodeF (free 2) (free 0) (free 1)) 0) 0

omit F B S in
theorem layer_project_sem (M : Model) (t r m N : M.Num) (K : M.Str) :
    Eval M (rectEnv t r (pairEnv m N)) (fun _=>K) layerProjectFormula↔
      row M N (suc M t) (node M m t r) K := Iff.rfl

theorem singlepath_implies_run (P : SinglePath M) : RUN M := by
  intro m s D0 D1 A hv h X hX
  let N:=layerSize M m h
  obtain ⟨E,hElen,hErows,hE⟩:=layer_matrix F B S (h:=h) (X:=X) hv
  have hN : strict M M.zero N := ⟨F.B9 _,(F.B1 _).symm⟩
  have hsH := layer_time_bound F B S m h (positive_of_strict F B S s m hv.1)
  obtain ⟨K,hK⟩:=P N E ⟨hN,hElen,hErows⟩
  have hPrefix:=layer_path_prefix F B S hv hK hE
  obtain ⟨H,hLen,hRows⟩:=rect_emit F B S (suc M h) m (pairEnv m N) (fun _=>K) layerProjectFormula
  have hRow : ∀ t,M.le t h→∀ r,strict M r m→
      (row M m t r H↔row M N (suc M t) (node M m t r) K) := by
    intro t ht r hr
    rw [hRows _ _ ((F.B11 _ _).mp ht) hr,layer_project_sem]
  have hStart:row M m M.zero s H := by
    obtain ⟨v,hv',hV,_⟩:=hK.2.2.1 _ (le_trans F B S _ _ _ (suc_le_suc F _ _ (F.B9 h)) hsH)
    have hTrans:=hK.2.2.2 _ hN _ hN v hv' hK.2.1 hV
    have he:=layer_zero_edge F B S ((hE _ _ hN hv').mp (hTrans.2 (fun z=>z)))
    rw [he] at hV
    exact (hRow _ (F.B9 _) _ hv.1).mpr hV
  have ho : ∀ t,M.le t h→OneHot M m t H := by
    intro t ht
    obtain ⟨r,hr,hR⟩:=hPrefix t ht
    have htime:=le_trans F B S _ _ _ (suc_le_suc F _ _ ht) hsH
    refine ⟨r,hr,(hRow _ ht _ hr).mpr hR,?_⟩
    intro v hv' hV
    have hV':= (hRow _ ht _ hv').mp hV
    have eqN:=oneHot_equal (hK.2.2.1 _ htime)
      (node_bound F B S _ _ _ _ ht hv') (node_bound F B S _ _ _ _ ht hr) hV' hR
    exact (node_unique F B S _ _ _ _ _ hv' hr eqN).2
  refine ⟨H,hLen,hStart,ho,?_⟩
  intro t ht u hu v hv' hU hV
  have hnext:=suc_le_of_strict F _ _ ht
  have hU':=(hRow _ ht.1 _ hu).mp hU
  have hV':=(hRow _ hnext _ hv').mp hV
  have htime:strict M (suc M t) N := strict_le_trans F B S _ _ _
    ⟨suc_le_suc F _ _ ht.1,fun he=>ht.2 (F.B2 _ _ he)⟩ hsH
  have huN:=node_bound F B S _ _ _ _ ht.1 hu
  have hvN:=node_bound F B S _ _ _ _ hnext hv'
  have hTrans:=hK.2.2.2 _ htime _ huN _ hvN hU' hV'
  obtain ⟨w,hw,he,hEdge⟩:=layer_live_edge F B S ht hu
    ((hE _ _ huN hvN).mp (hTrans.2 (fun z=>z)))
  have hEq: v=w := (node_unique F B S _ _ _ _ _ hv' hw he).2
  subst w
  rcases hEdge with ⟨he,hb⟩|⟨he,hb⟩
  · exact ⟨fun _=>hb,fun h=>False.elim (h he)⟩
  · exact ⟨fun h=>False.elim (he h),fun _=>hb⟩

theorem literal_run_iff_singlepath (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s RUNFormula↔Holds M n s SinglePathFormula := by
  rw [run_sentence_sem,singlepath_sem]
  exact ⟨run_implies_singlepath (basic_facts M B s) B s,singlepath_implies_run (basic_facts M B s) B s⟩

#print axioms graph_valid_sem
#print axioms path_record_sem
#print axioms singlepath_sem
#print axioms run_implies_singlepath
#print axioms layer_time_bound
#print axioms layer_zero_edge
#print axioms layer_live_edge
#print axioms layer_prefix_sem
#print axioms layer_path_prefix
#print axioms layer_project_sem
#print axioms singlepath_implies_run
#print axioms literal_run_iff_singlepath
end
end PaperI.RelDFA
