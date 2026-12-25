import PaperIIIGraphFlowResidual
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def countTableFormula (incoming : Bool) : Formula := countTableF (free 0) 0 1 incoming 0

theorem count_table_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Eval M n s (countTableFormula b)↔CountTable M (n 0) (s 0) (s 1) b := by
  cases b <;> simp only [countTableFormula,countTableF,CountTable,countBitF,countBit,bandF,band,edgeBitF,edgeBit,
    oneHotF,OneHot,PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,existsN,imp,lt,le,eq,atRow,addr,bit,free,len,
    add,mul,succ,one,zero,Eval,evalTerm,push,row,suc,strict,if_true,if_false]
  all_goals
    constructor
    · rintro ⟨hL,hRows⟩
      refine ⟨hL,?_⟩
      intro u hu
      obtain ⟨h0,hOH,hBound,hStep⟩:=hRows u hu.1 hu
      refine ⟨h0,?_,?_,?_⟩
      · intro i hi
        obtain ⟨a,_,ha,hA,hU⟩:=hOH i hi
        exact ⟨a,ha,hA,fun v hv=>hU _ hv.1 hv⟩
      · intro i a hi ha hA
        exact hBound _ hi _ ha.1 ha hA
      · intro i a c hi ha hc hA hC
        exact hStep _ hi.1 _ ha.1 _ hc.1 hi ha hc hA hC
    · rintro ⟨hL,hRows⟩
      refine ⟨hL,?_⟩
      intro u _ hu
      obtain ⟨h0,hOH,hBound,hStep⟩:=hRows u hu
      refine ⟨h0,?_,?_,?_⟩
      · intro i hi
        obtain ⟨a,ha,hA,hU⟩:=hOH i hi
        exact ⟨a,ha.1,ha,hA,fun v _ hv=>hU _ hv⟩
      · intro i hi a _ ha hA
        exact hBound _ _ hi ha hA
      · intro i _ a _ c _ hi ha hc hA hC
        exact hStep _ _ _ hi ha hc hA hC

def countRowsF (m : E) (X Y : Nat) : P :=
  PaperI.NativeFormula.and (le (len Y) (mul (succ m) (succ m)))
   (PaperI.NativeFormula.and (atRow (succ m) zero zero Y)
    (PaperI.NativeFormula.and (all m fun i=>oneHotF (succ m) i Y)
      (PaperI.NativeFormula.and (all m fun i=>all (succ m) fun a=>imp (lt a (succ m)) (imp (atRow (succ m) i a Y) (le a i)))
        (all m fun i=>all (succ m) fun a=>all (succ m) fun b=>imp (lt i m) (imp (lt a (succ m)) (imp (lt b (succ m))
          (imp (atRow (succ m) i a Y) (imp (atRow (succ m) (succ i) b Y)
            (PaperI.NativeFormula.and (imp (bit i X) (eq b (succ a)))
              (imp (PaperI.NativeFormula.not (bit i X)) (eq b a)))))))))))

def countRowsFormula : Formula := countRowsF (free 0) 0 1 0

theorem count_rows_formula_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s countRowsFormula↔CountRows M (n 0) (s 0) (s 1) := by
  simp only [countRowsFormula,countRowsF,CountRows,oneHotF,OneHot,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,existsN,imp,lt,le,eq,atRow,addr,bit,free,len,
    add,mul,succ,one,zero,Eval,evalTerm,push,row,suc,strict]
  constructor
  · rintro ⟨hL,h0,hOH,hBound,hStep⟩
    refine ⟨hL,h0,?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,_,ha,hA,hU⟩:=hOH i hi
      exact ⟨a,ha,hA,fun v hv=>hU _ hv.1 hv⟩
    · intro i a hi ha hA
      exact hBound _ hi _ ha.1 ha hA
    · intro i a c hi ha hc hA hC
      exact hStep _ hi.1 _ ha.1 _ hc.1 hi ha hc hA hC
  · rintro ⟨hL,h0,hOH,hBound,hStep⟩
    refine ⟨hL,h0,?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,hA,hU⟩:=hOH i hi
      exact ⟨a,ha.1,ha,hA,fun v _ hv=>hU _ hv⟩
    · intro i hi a _ ha hA
      exact hBound _ _ hi ha hA
    · intro i _ a _ c _ hi ha hc hA hC
      exact hStep _ _ _ hi ha hc hA hC

#print axioms count_table_sem
#print axioms count_rows_formula_sem
end
end PaperIII.GraphCert
