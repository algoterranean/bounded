import PaperIDFAProductIndex
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 4000000

def ProductEdge (M : Model) (m h : M.Num) (D0 D1 X : M.Str) (input : Prop)
    (u v : M.Num) : Prop :=
  (u=M.zero∧v=M.zero)∨
  ∃ t b r,M.le t h∧M.le b (suc M h)∧strict M r m∧u=pIndex M m h t b r∧
    ((t=h∧v=M.zero)∨(strict M t h∧
      ∃ c w,M.le c (suc M h)∧strict M w m∧v=pIndex M m h (suc M t) c w∧
        ParserStep M h t b c input ∧
        ((M.bit t X∧row M m r w D1)∨(¬M.bit t X∧row M m r w D0))))

def inputF (v : Bool) : P := fun _=>if v then .truth else .falsum

def productEdgeFormula (input : Bool) : Formula :=
  let u:=free 0
  let v:=free 1
  let m:=free 2
  let h:=free 3
  let B:=succ h
  let trans:=fun t r w=>NativeFormula.or
    (NativeFormula.and (bit t 2) (atRow m r w 1))
    (NativeFormula.and (NativeFormula.not (bit t 2)) (atRow m r w 0))
  let live:=fun t b r=>NativeFormula.and (lt t h)
    (existsN B fun c=>existsN m fun w=>
      NativeFormula.and (lt w m) (NativeFormula.and (eq v (pIndexF m h (succ t) c w))
        (NativeFormula.and (parserStepF h t b c (inputF input)) (trans t r w))))
  (NativeFormula.or (NativeFormula.and (eq u zero) (eq v zero))
    (existsN h fun t=>existsN B fun b=>existsN m fun r=>
      NativeFormula.and (lt r m) (NativeFormula.and (eq u (pIndexF m h t b r))
        (NativeFormula.or (NativeFormula.and (eq t h) (eq v zero)) (live t b r))))) 0

theorem product_edge_sem (M : Model) (m h u v : M.Num) (D0 D1 X : M.Str) (b : Bool) :
    Eval M (rectEnv u v (pairEnv m h)) (layerStrings D0 D1 X) (productEdgeFormula b)↔
      ProductEdge M m h D0 D1 X (b=true) u v := by
  cases b <;> simp only [productEdgeFormula,ProductEdge,pWidthF,pIndexF,nodeF,atRow,addr,parserStepF,ParserStep,
    NativeFormula.and,NativeFormula.or,NativeFormula.not,inputF,free,eq,le,lt,existsN,bit,add,mul,zero,one,succ,
    Eval,evalTerm,push,rectEnv,pairEnv,layerStrings,if_true,if_false,Nat.one_ne_zero,Bool.false_eq_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    pWidth,pIndex,node,row,strict,suc]
  all_goals
    constructor
    · rintro (hh|⟨t,ht,z,hz,r,hr,hr',he,hh⟩)
      · exact Or.inl hh
      · refine Or.inr ⟨t,z,r,ht,hz,hr',he,?_⟩
        rcases hh with hh|⟨ht',c,hc,w,hw,hw',he,hStep,hT⟩
        · exact Or.inl hh
        · exact Or.inr ⟨ht',c,w,hc,hw',he,hStep,hT⟩
    · rintro (hh|⟨t,z,r,ht,hz,hr,he,hh⟩)
      · exact Or.inl hh
      · refine Or.inr ⟨t,ht,z,hz,r,hr.1,hr,he,?_⟩
        rcases hh with hh|⟨ht',c,w,hc,hw,he,hStep,hT⟩
        · exact Or.inl hh
        · exact Or.inr ⟨ht',c,hc,w,hw.1,hw,he,hStep,hT⟩

def productAcceptFormula : Formula :=
  (existsN (free 2) fun t=>existsN (free 2) fun b=>existsN (free 1) fun r=>
    NativeFormula.and (lt r (free 1)) (NativeFormula.and (eq t (add b b))
      (eq (free 0) (pIndexF (free 1) (free 2) t b r)))) 0

def ProductAccept (M : Model) (m h u : M.Num) : Prop :=
  ∃ t b r,M.le t h∧M.le b h∧strict M r m∧t=M.add b b∧u=pIndex M m h t b r

theorem product_accept_sem (M : Model) (m h u : M.Num) (S : SEnv M) :
    Eval M (push u (pairEnv m h)) S productAcceptFormula↔ProductAccept M m h u := by
  simp only [productAcceptFormula,ProductAccept,existsN,NativeFormula.and,free,eq,lt,add,mul,succ,one,
    pWidthF,pIndexF,nodeF,addr,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,
    pWidth,pIndex,node,strict,suc]
  constructor
  · rintro ⟨t,ht,b,hb,r,hr,hr',he,hP⟩
    exact ⟨t,b,r,ht,hb,hr',he,hP⟩
  · rintro ⟨t,b,r,ht,hb,hr,he,hP⟩
    exact ⟨t,ht,b,hb,r,hr.1,hr,he,hP⟩

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem product_edge_live {m h t b r v : M.Num} {D0 D1 X : M.Str} {χ : Prop}
    (ht:strict M t h) (hb:M.le b (suc M h)) (hr:strict M r m)
    (H : ProductEdge M m h D0 D1 X χ (pIndex M m h t b r) v) :
    ∃ c w,M.le c (suc M h)∧strict M w m∧v=pIndex M m h (suc M t) c w∧
      ParserStep M h t b c χ∧
      ((M.bit t X∧row M m r w D1)∨(¬M.bit t X∧row M m r w D0)) := by
  rcases H with ⟨he,_⟩|⟨t',b',r',ht',hb',hr',he,hstep⟩
  · exact False.elim (F.B1 _ he)
  · obtain ⟨h1,h2,h3⟩:=p_unique F B S _ _ _ _ _ _ _ _ hb hb' hr hr' he
    subst t';subst b';subst r'
    rcases hstep with ⟨he,_⟩|⟨_,h⟩
    · exact False.elim (ht.2 he)
    · exact h

theorem product_edge_total {m h s : M.Num} {D0 D1 A X : M.Str}
    (H : Valid M m s D0 D1 A) (u : M.Num) (hu : strict M u (pSize M m h)) (χ : Prop) :
    ∃ v,strict M v (pSize M m h)∧ProductEdge M m h D0 D1 X χ u v∧
      ∀ w,strict M w (pSize M m h)→ProductEdge M m h D0 D1 X χ u w→w=v := by
  classical
  have h0:strict M M.zero (pSize M m h) := ⟨F.B9 _,(F.B1 _).symm⟩
  rcases p_cover F B S m h u (positive_of_strict F B S s m H.1) hu with rfl|⟨t,b,r,ht,hb,hr,he⟩
  · refine ⟨M.zero,h0,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro w _ hw
    rcases hw with ⟨_,hh⟩|⟨t,b,r,_,_,_,h,_⟩
    · exact hh
    · exact False.elim (F.B1 _ h.symm)
  · by_cases hEnd:t=h
    · refine ⟨M.zero,h0,Or.inr ⟨t,b,r,ht,hb,hr,he,Or.inl ⟨hEnd,rfl⟩⟩,?_⟩
      intro w _ hh
      rcases hh with ⟨hz,_⟩|⟨t',b',r',ht',hb',hr',hh,hstep⟩
      · exact False.elim (F.B1 _ (he.symm.trans hz))
      · obtain ⟨h1,h2,h3⟩:=p_unique F B S _ _ _ _ _ _ _ _ hb hb' hr hr' (he.symm.trans hh)
        subst t';subst b';subst r'
        rcases hstep with ⟨_,h⟩|⟨h,_⟩
        · exact h
        · exact False.elim (h.2 hEnd)
    · have ht':strict M t h := ⟨ht,hEnd⟩
      obtain ⟨c,hc,hStep,hCU⟩:=parser_step_total F B S h t b ht' hb χ
      let D:=if M.bit t X then D1 else D0
      have hD:OneHot M m r D := by
        by_cases hb':M.bit t X
        · simpa [D,hb'] using (H.2.2.2.2 r hr).2
        · simpa [D,hb'] using (H.2.2.2.2 r hr).1
      obtain ⟨v,hv,hV,hVU⟩:=hD
      have hBit:(M.bit t X∧row M m r v D1)∨(¬M.bit t X∧row M m r v D0) := by
        by_cases htX:M.bit t X
        · exact Or.inl ⟨htX,by simpa [D,htX] using hV⟩
        · exact Or.inr ⟨htX,by simpa [D,htX] using hV⟩
      refine ⟨pIndex M m h (suc M t) c v,p_bound F B S _ _ _ _ _ (suc_le_of_strict F _ _ ht') hc hv,
        Or.inr ⟨t,b,r,ht,hb,hr,he,Or.inr ⟨ht',c,v,hc,hv,rfl,hStep,hBit⟩⟩,?_⟩
      intro w _ hh
      rw [he] at hh
      obtain ⟨c',v',hc',hv',he',hStep',hBit'⟩:=product_edge_live F B S ht' hb hr hh
      have hCE:=hCU c' hc' hStep'
      have hVE:v'=v := hVU v' hv' (by
        rcases hBit' with ⟨hh,h⟩|⟨hh,h⟩
        · simpa [D,hh] using h
        · simpa [D,hh] using h)
      rw [he',hCE,hVE]

theorem product_matrix {m h s : M.Num} {D0 D1 A X : M.Str}
    (H : Valid M m s D0 D1 A) (b : Bool) :
    ∃ E : M.Str,M.le (M.length E) (M.mul (pSize M m h) (pSize M m h))∧
      (∀ u,strict M u (pSize M m h)→OneHot M (pSize M m h) u E)∧
      ∀ u v,strict M u (pSize M m h)→strict M v (pSize M m h)→
        (row M (pSize M m h) u v E↔ProductEdge M m h D0 D1 X (b=true) u v) := by
  obtain ⟨E,hL,hRows⟩:=rect_emit F B S (pSize M m h) (pSize M m h)
    (pairEnv m h) (layerStrings D0 D1 X) (productEdgeFormula b)
  have hEq : ∀ u v,strict M u (pSize M m h)→strict M v (pSize M m h)→
      (row M (pSize M m h) u v E↔ProductEdge M m h D0 D1 X (b=true) u v) := by
    intro u v hu hv;rw [hRows _ _ hu hv,product_edge_sem]
  refine ⟨E,hL,?_,hEq⟩
  intro u hu
  obtain ⟨v,hv,hE,hU⟩:=product_edge_total F B S (X:=X) H u hu (b=true)
  exact ⟨v,hv,(hEq _ _ hu hv).mpr hE,fun w hw hW=>hU w hw ((hEq _ _ hu hw).mp hW)⟩

theorem product_accept_string (m h : M.Num) :
    ∃ A : M.Str,M.le (M.length A) (pSize M m h)∧
      ∀ u,strict M u (pSize M m h)→(M.bit u A↔ProductAccept M m h u) := by
  obtain ⟨A,hA,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B productAcceptFormula
    (pairEnv m h) S (pSize M m h)
  exact ⟨A,hA,fun u hu=>(hBits u hu).trans (product_accept_sem M m h u S)⟩

theorem product_dfa {m h s : M.Num} {D0 D1 A X : M.Str}
    (H : Valid M m s D0 D1 A) :
    ∃ D0' D1' A',Valid M (pSize M m h) (pIndex M m h M.zero M.zero s) D0' D1' A'∧
      (∀ u v,strict M u (pSize M m h)→strict M v (pSize M m h)→
        (row M (pSize M m h) u v D0'↔ProductEdge M m h D0 D1 X False u v))∧
      (∀ u v,strict M u (pSize M m h)→strict M v (pSize M m h)→
        (row M (pSize M m h) u v D1'↔ProductEdge M m h D0 D1 X True u v))∧
      ∀ u,strict M u (pSize M m h)→(M.bit u A'↔ProductAccept M m h u) := by
  obtain ⟨D0',hL0,hR0,hE0⟩:=product_matrix F B S (h:=h) (X:=X) H false
  obtain ⟨D1',hL1,hR1,hE1⟩:=product_matrix F B S (h:=h) (X:=X) H true
  obtain ⟨A',hA,hAB⟩:=product_accept_string F B S m h
  refine ⟨D0',D1',A',⟨p_bound F B S _ _ _ _ _ (F.B9 _) (F.B9 _) H.1,hL0,hL1,hA,
    fun u hu=>⟨hR0 u hu,hR1 u hu⟩⟩,?_,?_,hAB⟩
  · simpa only [Bool.false_eq_true] using hE0
  · simpa only [eq_self] using hE1

#print axioms product_edge_sem
#print axioms product_accept_sem
#print axioms product_edge_live
#print axioms product_edge_total
#print axioms product_matrix
#print axioms product_accept_string
#print axioms product_dfa
end
end PaperI.RelDFA
