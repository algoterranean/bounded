import PaperIIIGraphKonigMatching
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def coverF (t k : E) (G C : Nat) : P :=
  PaperI.NativeFormula.and (orderedF (tagWidthF t) k C)
    (all t fun u=>all t fun v=>imp (lt u t) (imp (lt zero v) (imp (atRow (succ t) u v G)
      (PaperI.NativeFormula.or (memberF (tagWidthF t) k (leftTagF u) C)
        (memberF (tagWidthF t) k (rightTagF v) C)))))

def partialF (t k : E) (G U A : Nat) : P :=
  let m:=succ t
  PaperI.NativeFormula.and (orderedF m k U)
   (PaperI.NativeFormula.and (all m fun u=>imp (lt u m) (imp (memberF m k u U) (lt u t)))
   (PaperI.NativeFormula.and (le (len A) (mul m m))
   (PaperI.NativeFormula.and
    (all t fun u=>imp (lt u t) (imp (memberF m k u U)
      (existsN t fun v=>PaperI.NativeFormula.and (lt zero v) (atRow m u v A))))
    (PaperI.NativeFormula.and
      (all t fun u=>all t fun v=>imp (lt u t) (imp (atRow m u v A)
        (PaperI.NativeFormula.and (memberF m k u U)
          (PaperI.NativeFormula.and (PaperI.NativeFormula.not (eq v zero)) (atRow m u v G)))))
      (PaperI.NativeFormula.and
        (all t fun u=>all t fun v=>all t fun w=>imp (lt u t)
          (imp (atRow m u v A) (imp (atRow m u w A) (eq v w))))
        (all t fun u=>all t fun w=>all t fun v=>imp (lt u t) (imp (lt w t)
          (imp (atRow m u v A) (imp (atRow m w v A) (eq u w))))))))))

def coverFormula : Formula := coverF (free 1) (free 0) 3 0 0
def partialFormula : Formula := partialF (free 1) (free 0) 3 2 1 0

theorem cover_formula_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s coverFormula↔Cover M (n 1) (n 0) (s 3) (s 0) := by
  simp only [coverFormula,coverF,orderedF,Cover,Ordered,oneHotF,OneHot,memberF,Member,
    tagWidthF,leftTagF,rightTagF,coverWidth,leftTag,rightTag,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,all,existsN,imp,le,lt,eq,atRow,addr,bit,free,len,add,mul,succ,one,zero,
    Eval,evalTerm,push,row,suc,strict,targetF,vertexF,target,vertex,nv,ATGPaperIIIModEntail.numValue]
  constructor
  · rintro ⟨⟨hL,hC,hOrd⟩,hEdges⟩
    refine ⟨⟨hL,?_,?_⟩,?_⟩
    · intro i hi
      obtain ⟨r,_,hr,hR,hUni⟩:=hC i hi.1 hi
      exact ⟨r,hr,hR,fun v hv=>hUni v hv.1 hv⟩
    · intro i j u v hi hj hij hu hv hI hJ
      exact hOrd i hi.1 j hj.1 u hu.1 v hv.1 hi hj hij hu hv hI hJ
    · intro u v hu hv hvT hE
      rcases hEdges u hu.1 v hvT hu hv hE with ⟨i,_,hi,hI⟩|⟨i,_,hi,hI⟩
      · exact Or.inl ⟨i,hi,hI⟩
      · exact Or.inr ⟨i,hi,hI⟩
  · rintro ⟨⟨hL,hC,hOrd⟩,hEdges⟩
    refine ⟨⟨hL,?_,?_⟩,?_⟩
    · intro i _ hi
      obtain ⟨r,hr,hR,hUni⟩:=hC i hi
      exact ⟨r,hr.1,hr,hR,fun v _ hv=>hUni v hv⟩
    · intro i _ j _ u _ v _ hi hj hij hu hv hI hJ
      exact hOrd i j u v hi hj hij hu hv hI hJ
    · intro u _ v hvT hu hv hE
      rcases hEdges u v hu hv hvT hE with ⟨i,hi,hI⟩|⟨i,hi,hI⟩
      · exact Or.inl ⟨i,hi.1,hi,hI⟩
      · exact Or.inr ⟨i,hi.1,hi,hI⟩

theorem partial_formula_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s partialFormula↔PartialMatching M (n 1) (n 0) (s 3) (s 2) (s 1) := by
  simp only [partialFormula,partialF,orderedF,PartialMatching,Ordered,oneHotF,OneHot,memberF,Member,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,existsN,imp,le,lt,eq,atRow,addr,bit,free,len,add,mul,succ,one,zero,
    Eval,evalTerm,push,row,suc,strict]
  constructor
  · rintro ⟨⟨hL,hC,hOrd⟩,hLeft,hLen,hSat,hEdge,hUni,hInj⟩
    refine ⟨⟨hL,?_,?_⟩,?_,hLen,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨r,_,hr,hR,hUnique⟩:=hC i hi.1 hi
      exact ⟨r,hr,hR,fun v hv=>hUnique v hv.1 hv⟩
    · intro i j u v hi hj hij hu hv hI hJ
      exact hOrd i hi.1 j hj.1 u hu.1 v hv.1 hi hj hij hu hv hI hJ
    · rintro u hu ⟨i,hi,hI⟩
      exact hLeft u hu.1 hu ⟨i,hi.1,hi,hI⟩
    · rintro u hu ⟨i,hi,hI⟩
      obtain ⟨v,hvT,hv,hR⟩:=hSat u hu.1 hu ⟨i,hi.1,hi,hI⟩
      exact ⟨v,hv,hvT,hR⟩
    · intro u v hu hv hA
      obtain ⟨⟨i,_,hi,hI⟩,hv0,hE⟩:=hEdge u hu.1 v hv hu hA
      exact ⟨⟨i,hi,hI⟩,hv0,hE⟩
    · intro u v w hu hv hw hA hB
      exact hUni u hu.1 v hv w hw hu hA hB
    · intro u w v hu hw hv hA hB
      exact hInj u hu.1 w hw.1 v hv hu hw hA hB
  · rintro ⟨⟨hL,hC,hOrd⟩,hLeft,hLen,hSat,hEdge,hUni,hInj⟩
    refine ⟨⟨hL,?_,?_⟩,?_,hLen,?_,?_,?_,?_⟩
    · intro i _ hi
      obtain ⟨r,hr,hR,hUnique⟩:=hC i hi
      exact ⟨r,hr.1,hr,hR,fun v _ hv=>hUnique v hv⟩
    · intro i _ j _ u _ v _ hi hj hij hu hv hI hJ
      exact hOrd i j u v hi hj hij hu hv hI hJ
    · rintro u _ hu ⟨i,_,hi,hI⟩
      exact hLeft u hu ⟨i,hi,hI⟩
    · rintro u _ hu ⟨i,_,hi,hI⟩
      obtain ⟨v,hv,hvT,hR⟩:=hSat u hu ⟨i,hi,hI⟩
      exact ⟨v,hvT,hv,hR⟩
    · intro u _ v hv hu hA
      obtain ⟨⟨i,hi,hI⟩,hv0,hE⟩:=hEdge u v hu hv hA
      exact ⟨⟨i,hi.1,hi,hI⟩,hv0,hE⟩
    · intro u _ v hv w hw hu hA hB
      exact hUni u v w hu hv hw hA hB
    · intro u _ w _ v hv hu hw hA hB
      exact hInj u w v hu hw hv hA hB

def konigFormula : FullFormula :=
  .allN (.allS (.implies (.bounded (le (len 0) (mul (succ (free 0)) (succ (free 0))) 0))
    (.someN (.someS (.someS (.someS (.and (.bounded partialFormula) (.bounded coverFormula))))))))

theorem konig_formula_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s konigFormula↔
      ∀ t E,M.le (M.length E) (M.mul (suc M t) (suc M t))→
        ∃ k U A C,PartialMatching M t k E U A∧Cover M t k E C := by
  simp only [konigFormula,Holds,cover_formula_sem,partial_formula_sem,push,Eval,evalTerm,le,len,free,mul,succ,add,one,suc]

#print axioms cover_formula_sem
#print axioms partial_formula_sem
#print axioms konig_formula_sem
end
end PaperIII.GraphCert
