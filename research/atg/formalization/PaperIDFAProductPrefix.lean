import PaperIDFAProductMatrix
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def EdgeCodes (M : Model) (m h : M.Num) (D0 D1 X E0 E1 : M.Str) : Prop :=
  (∀ u v,strict M u (pSize M m h)→strict M v (pSize M m h)→
    (row M (pSize M m h) u v E0↔ProductEdge M m h D0 D1 X False u v))∧
  (∀ u v,strict M u (pSize M m h)→strict M v (pSize M m h)→
    (row M (pSize M m h) u v E1↔ProductEdge M m h D0 D1 X True u v))

def productPrefixFormula : Formula :=
  (existsN (succ (free 2)) fun b=>existsN (free 1) fun r=>
    NativeFormula.and (lt r (free 1))
      (atRow (pSizeF (free 1) (free 2)) (free 0)
        (pIndexF (free 1) (free 2) (free 0) b r) 0)) 0

theorem product_prefix_sem (M : Model) (t m h : M.Num) (K : M.Str) :
    Eval M (push t (pairEnv m h)) (fun _=>K) productPrefixFormula↔
    ∃ b r,M.le b (suc M h)∧strict M r m∧row M (pSize M m h) t (pIndex M m h t b r) K := by
  simp only [productPrefixFormula,pSizeF,pAreaF,pWidthF,pIndexF,nodeF,addr,atRow,
    NativeFormula.and,existsN,free,lt,eq,le,bit,add,mul,succ,one,
    Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,
    pSize,pArea,pWidth,pIndex,node,row,strict,suc]
  constructor
  · rintro ⟨b,hb,r,hr,hr',hP⟩
    exact ⟨b,r,hb,hr',hP⟩
  · rintro ⟨b,r,hb,hr,hP⟩
    exact ⟨b,hb,r,hr.1,hr,hP⟩

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem product_edge_at {m h t u v L s : M.Num} {D0 D1 X E0 E1 K : M.Str}
    {χ : M.Num→Prop} (E : EdgeCodes M m h D0 D1 X E0 E1)
    (H : RunI M (pSize M m h) s L E0 E1 K χ)
    (ht:strict M t L) (hu:strict M u (pSize M m h)) (hv:strict M v (pSize M m h))
    (hU:row M (pSize M m h) t u K) (hV:row M (pSize M m h) (suc M t) v K) :
    ProductEdge M m h D0 D1 X (χ t) u v := by
  classical
  have hTrans:=H.2.2.2 t ht u hu v hv hU hV
  by_cases hχ:χ t
  · have he:χ t=True := propext ⟨fun _=>True.intro,fun _=>hχ⟩
    rw [he]
    exact (E.2 _ _ hu hv).mp (hTrans.1 hχ)
  · have he:χ t=False := propext ⟨hχ,False.elim⟩
    rw [he]
    exact (E.1 _ _ hu hv).mp (hTrans.2 hχ)

theorem product_prefix {m h s L : M.Num} {D0 D1 A X E0 E1 K : M.Str}
    {χ : M.Num→Prop} (hv : Valid M m s D0 D1 A)
    (E : EdgeCodes M m h D0 D1 X E0 E1)
    (H : RunI M (pSize M m h) (pIndex M m h M.zero M.zero s) L E0 E1 K χ) :
    ∀ t,M.le t h→M.le t L→∃ b r,M.le b (suc M h)∧strict M r m∧
      row M (pSize M m h) t (pIndex M m h t b r) K := by
  intro t ht hL
  apply (product_prefix_sem M t m h K).mp
  apply bounded_induction F B productPrefixFormula (pairEnv m h) (fun _=>K) t
  · exact (product_prefix_sem M M.zero m h K).mpr ⟨M.zero,s,F.B9 _,hv.1,H.2.1⟩
  · intro i hi hP
    have hih:=strict_le_trans F B S _ _ _ hi ht
    have hiL:=strict_le_trans F B S _ _ _ hi hL
    obtain ⟨b,r,hb,hr,hR⟩:=(product_prefix_sem M i m h K).mp hP
    obtain ⟨v,hv',hV,_⟩:=H.2.2.1 _ (suc_le_of_strict F _ _ hiL)
    have hu:=p_bound F B S _ _ _ _ _ hih.1 hb hr
    have he:=product_edge_at F B S E H hiL hu hv' hR hV
    obtain ⟨c,w,hc,hw,he',_,_⟩:=product_edge_live F B S hih hb hr he
    rw [he'] at hV
    exact (product_prefix_sem M (suc M i) m h K).mpr ⟨c,w,hc,hw,hV⟩

def productProjectFormula : Formula :=
  (existsN (succ (free 3)) fun b=>atRow (pSizeF (free 2) (free 3)) (free 0)
    (pIndexF (free 2) (free 3) (free 0) b (free 1)) 0) 0

omit F B S in
theorem product_project_sem (M : Model) (t r m h : M.Num) (K : M.Str) :
    Eval M (rectEnv t r (pairEnv m h)) (fun _=>K) productProjectFormula↔
      ∃ b,M.le b (suc M h)∧row M (pSize M m h) t (pIndex M m h t b r) K := Iff.rfl

theorem product_extract {m h s L : M.Num} {D0 D1 A X E0 E1 K : M.Str}
    {χ : M.Num→Prop} (hv : Valid M m s D0 D1 A)
    (E : EdgeCodes M m h D0 D1 X E0 E1)
    (H : RunI M (pSize M m h) (pIndex M m h M.zero M.zero s) L E0 E1 K χ)
    (hhL : M.le h L) :
    ∃ P,RunI M m s h D0 D1 P (fun i=>M.bit i X) := by
  obtain ⟨P,hLen,hRows⟩:=rect_emit F B S (suc M h) m (pairEnv m h) (fun _=>K) productProjectFormula
  have hRow : ∀ t,M.le t h→∀ r,strict M r m→
      (row M m t r P↔∃ b,M.le b (suc M h)∧row M (pSize M m h) t (pIndex M m h t b r) K) := by
    intro t ht r hr
    rw [hRows _ _ ((F.B11 _ _).mp ht) hr,product_project_sem]
  have hStart:= (hRow _ (F.B9 _) _ hv.1).mpr ⟨M.zero,F.B9 _,H.2.1⟩
  have hOH : ∀ t,M.le t h→OneHot M m t P := by
    intro t ht
    have htL:=le_trans F B S _ _ _ ht hhL
    obtain ⟨b,r,hb,hr,hR⟩:=product_prefix F B S hv E H t ht htL
    refine ⟨r,hr,(hRow _ ht _ hr).mpr ⟨b,hb,hR⟩,?_⟩
    intro v hv' hV
    obtain ⟨c,hc,hC⟩:=(hRow _ ht _ hv').mp hV
    have hEq:=oneHot_equal (H.2.2.1 _ htL)
      (p_bound F B S _ _ _ _ _ ht hc hv') (p_bound F B S _ _ _ _ _ ht hb hr) hC hR
    exact (p_unique F B S _ _ _ _ _ _ _ _ hc hb hv' hr hEq).2.2
  refine ⟨P,hLen,hStart,hOH,?_⟩
  intro t ht u hu v hv' hU hV
  have hNext:=suc_le_of_strict F _ _ ht
  obtain ⟨b,hb,hB⟩:=(hRow _ ht.1 _ hu).mp hU
  obtain ⟨c,hc,hC⟩:=(hRow _ hNext _ hv').mp hV
  have hT:=product_edge_at F B S E H (strict_le_trans F B S _ _ _ ht hhL)
    (p_bound F B S _ _ _ _ _ ht.1 hb hu) (p_bound F B S _ _ _ _ _ hNext hc hv') hB hC
  obtain ⟨d,w,hd,hw,hEq,_,hE⟩:=product_edge_live F B S ht hb hu hT
  have he:v=w := (p_unique F B S _ _ _ _ _ _ _ _ hc hd hv' hw hEq).2.2
  subst w
  rcases hE with ⟨he,hb⟩|⟨he,hb⟩
  · exact ⟨fun _=>hb,fun h=>False.elim (h he)⟩
  · exact ⟨fun h=>False.elim (he h),fun _=>hb⟩

#print axioms product_prefix_sem
#print axioms product_edge_at
#print axioms product_prefix
#print axioms product_project_sem
#print axioms product_extract
end
end PaperI.RelDFA
