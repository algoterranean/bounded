import PaperIDFAParserInvariant
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3500000

def blockF (t b : E) (X : Nat) : P :=
  NativeFormula.and (le b t) (all t fun i=>imp (lt i t) (NativeFormula.iff (bit i X) (le b i)))

def parserInvF (h t b : E) (X : Nat) : P :=
  NativeFormula.or (blockF t b X)
    (NativeFormula.and (eq b (succ h)) (NativeFormula.not (existsN t fun c=>blockF t c X)))

def productInvariantFormula : Formula :=
  let t:=free 0
  let m:=free 1
  let h:=free 2
  (existsN (succ h) fun b=>existsN m fun r=>
    NativeFormula.and (lt r m)
      (NativeFormula.and (atRow (pSizeF m h) t (pIndexF m h t b r) 0)
        (parserInvF h t b 1))) 0

theorem product_invariant_sem (M : Model) (t m h : M.Num) (K Y : M.Str) :
    Eval M (push t (pairEnv m h)) (pairEnv K Y) productInvariantFormula↔
    ∃ b r,M.le b (suc M h)∧strict M r m∧row M (pSize M m h) t (pIndex M m h t b r) K∧
      ParserInv M (fun i=>M.bit i Y) h t b := by
  simp only [productInvariantFormula,parserInvF,blockF,ParserInv,Block,
    pSizeF,pAreaF,pWidthF,pIndexF,nodeF,atRow,addr,NativeFormula.and,NativeFormula.or,NativeFormula.not,NativeFormula.iff,
    existsN,all,imp,free,lt,le,eq,bit,add,mul,succ,one,
    Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,
    pSize,pArea,pWidth,pIndex,node,row,strict,suc]
  have hEquiv (b : M.Num) : (M.le b t∧∀ i,M.le i t→(M.le i t∧i≠t)→
      (M.bit i Y→M.le b i)∧(M.le b i→M.bit i Y))↔
      (M.le b t∧∀ i,M.le i t∧i≠t→(M.bit i Y↔M.le b i)) := by
    constructor
    · rintro ⟨hb,H⟩;exact ⟨hb,fun i hi=>⟨(H i hi.1 hi).1,(H i hi.1 hi).2⟩⟩
    · rintro ⟨hb,H⟩;exact ⟨hb,fun i _ hi=>⟨(H i hi).mp,(H i hi).mpr⟩⟩
  have hNo : (¬∃ c,M.le c t∧(M.le c t∧∀ i,M.le i t→(M.le i t∧i≠t)→
    (M.bit i Y→M.le c i)∧(M.le c i→M.bit i Y)))↔
    ¬∃ c,M.le c t∧∀ i,M.le i t∧i≠t→(M.bit i Y↔M.le c i) := by
    constructor
    · intro H; rintro ⟨c,hc,hC⟩;exact H ⟨c,hc,(hEquiv c).mpr ⟨hc,hC⟩⟩
    · intro H; rintro ⟨c,_,hc⟩;exact H ⟨c,(hEquiv c).mp hc⟩
  constructor
  · rintro ⟨b,hb,r,hr,hr',hR,hInv⟩
    refine ⟨b,r,hb,hr',hR,?_⟩
    rcases hInv with hInv|⟨he,hInv⟩
    · exact Or.inl ((hEquiv b).mp hInv)
    · exact Or.inr ⟨he,hNo.mp hInv⟩
  · rintro ⟨b,r,hb,hr,hR,hInv⟩
    refine ⟨b,hb,r,hr.1,hr,hR,?_⟩
    rcases hInv with hInv|⟨he,hInv⟩
    · exact Or.inl ((hEquiv b).mpr hInv)
    · exact Or.inr ⟨he,hNo.mpr hInv⟩

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem product_invariant {m h s L : M.Num} {D0 D1 A X Y E0 E1 K : M.Str}
    (hv : Valid M m s D0 D1 A) (E : EdgeCodes M m h D0 D1 X E0 E1)
    (H : RunI M (pSize M m h) (pIndex M m h M.zero M.zero s) L E0 E1 K (fun i=>M.bit i Y)) :
    ∀ t,M.le t h→M.le t L→
      ∃ b r,M.le b (suc M h)∧strict M r m∧row M (pSize M m h) t (pIndex M m h t b r) K∧
        ParserInv M (fun i=>M.bit i Y) h t b := by
  intro t ht hL
  apply (product_invariant_sem M t m h K Y).mp
  apply bounded_induction F B productInvariantFormula (pairEnv m h) (pairEnv K Y) t
  · exact (product_invariant_sem M M.zero m h K Y).mpr
      ⟨M.zero,s,F.B9 _,hv.1,H.2.1,Or.inl (block_zero F B S _)⟩
  · intro i hi hP
    have hih:=strict_le_trans F B S _ _ _ hi ht
    have hiL:=strict_le_trans F B S _ _ _ hi hL
    obtain ⟨b,r,hb,hr,hR,hInv⟩:=(product_invariant_sem M i m h K Y).mp hP
    obtain ⟨v,hv',hV,_⟩:=H.2.2.1 _ (suc_le_of_strict F _ _ hiL)
    have hu:=p_bound F B S _ _ _ _ _ hih.1 hb hr
    have he:=product_edge_at F B S E H hiL hu hv' hR hV
    obtain ⟨c,w,hc,hw,he',hStep,_⟩:=product_edge_live F B S hih hb hr he
    rw [he'] at hV
    exact (product_invariant_sem M (suc M i) m h K Y).mpr
      ⟨c,w,hc,hw,hV,parser_preserves F B S hih hInv hStep⟩

def EqLang (M : Model) (L : M.Num) (Y : M.Str) : Prop :=
  ∃ a,Block M (fun i=>M.bit i Y) L a∧L=M.add a a

theorem product_accept_live (m h t b r : M.Num) (ht:M.le t h) (hb:M.le b (suc M h)) (hr:strict M r m) :
    ProductAccept M m h (pIndex M m h t b r)↔(M.le b h∧t=M.add b b) := by
  constructor
  · rintro ⟨t',b',r',ht',hb',hr',he,hP⟩
    obtain ⟨h1,h2,h3⟩:=p_unique F B S _ _ _ _ _ _ _ _ hb (le_suc F _ _ hb') hr hr' hP
    exact ⟨by rw [h2];exact hb',by rw [h1,h2];exact he⟩
  · intro H
    exact ⟨t,b,r,ht,H.1,hr,H.2,rfl⟩

theorem product_short_correct {m h s L : M.Num} {D0 D1 A X Y E0 E1 Q K : M.Str}
    (hv : Valid M m s D0 D1 A) (E : EdgeCodes M m h D0 D1 X E0 E1)
    (H : RunI M (pSize M m h) (pIndex M m h M.zero M.zero s) L E0 E1 K (fun i=>M.bit i Y))
    (Qspec : ∀ u,strict M u (pSize M m h)→(M.bit u Q↔ProductAccept M m h u))
    (hL : M.le L h) :
    Accept M (pSize M m h) L Q K↔EqLang M L Y := by
  obtain ⟨b,r,hb,hr,hR,hInv⟩:=product_invariant F B S hv E H L hL (le_refl F _)
  have hU:=p_bound F B S _ _ _ _ _ hL hb hr
  have hA:Accept M (pSize M m h) L Q K↔M.bit (pIndex M m h L b r) Q := by
    constructor
    · rintro ⟨v,hv',hV,hQ⟩
      have he:=oneHot_equal (H.2.2.1 _ (le_refl F _)) hv' hU hV hR
      rwa [he] at hQ
    · intro hQ;exact ⟨_,hU,hR,hQ⟩
  rw [hA,Qspec _ hU,product_accept_live F B S _ _ _ _ _ hL hb hr]
  exact block_correct_eq F B S hL hInv

#print axioms product_invariant_sem
#print axioms product_invariant
#print axioms product_accept_live
#print axioms product_short_correct
end
end PaperI.RelDFA
