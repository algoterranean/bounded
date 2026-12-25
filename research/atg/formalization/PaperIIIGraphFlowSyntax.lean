import PaperIIIGraphFlowTableSyntax
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def flowGraphF (m s t : E) (G : Nat) : P :=
  PaperI.NativeFormula.and (graphValidF m s t G false)
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (eq s t))
      (PaperI.NativeFormula.and (all m fun u=>imp (lt u m) (PaperI.NativeFormula.not (atRow m u s G)))
        (all m fun u=>imp (lt u m) (PaperI.NativeFormula.not (atRow m t u G)))))

def flowCoreF (m s t v : E) (G A O I : Nat) : P :=
  PaperI.NativeFormula.and (le (len A) (mul m m))
    (PaperI.NativeFormula.and (all m fun u=>all m fun w=>imp (lt u m) (imp (lt w m)
      (imp (atRow m u w A) (atRow m u w G))))
      (PaperI.NativeFormula.and (le v m)
        (PaperI.NativeFormula.and (countBitF m s m v O)
          (PaperI.NativeFormula.and (countBitF m t m v I)
            (all m fun u=>all m fun a=>all m fun b=>imp (lt u m) (imp (PaperI.NativeFormula.not (eq u s))
              (imp (PaperI.NativeFormula.not (eq u t)) (imp (countBitF m u m a O)
                (imp (countBitF m u m b I) (eq a b))))))))))

def cutCoreF (m s t v : E) (G C X Y : Nat) : P :=
  PaperI.NativeFormula.and (le (len C) m)
    (PaperI.NativeFormula.and (bit s C)
      (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit t C))
        (PaperI.NativeFormula.and (le (len X) (mul m m))
          (PaperI.NativeFormula.and (all m fun u=>all m fun w=>imp (lt u m) (imp (lt w m)
            (PaperI.NativeFormula.iff (atRow m u w X) (PaperI.NativeFormula.and (atRow m u w G)
              (PaperI.NativeFormula.and (bit u C) (PaperI.NativeFormula.not (bit w C)))))))
              (PaperI.NativeFormula.and (lt v (succ (mul m m))) (atRow (succ (mul m m)) (mul m m) v Y))))))

def flowGraphFormula : Formula := flowGraphF (free 0) (free 1) (free 2) 0 0
def flowCoreFormula : Formula := flowCoreF (free 0) (free 1) (free 2) (free 3) 0 1 2 3 0
def cutCoreFormula : Formula := cutCoreF (free 0) (free 1) (free 2) (free 3) 0 1 2 3 0

def FlowCore (M : Model) (m s t v : M.Num) (E A O I : M.Str) : Prop :=
  M.le (M.length A) (M.mul m m)∧
  (∀ u w,strict M u m→strict M w m→ row M m u w A→ row M m u w E)∧
  M.le v m∧countBit M m s m v O∧countBit M m t m v I∧
  ∀ u a b,strict M u m→u≠s→u≠t→M.le a m→M.le b m→
    countBit M m u m a O→ countBit M m u m b I→ a=b

def CutCore (M : Model) (m s t v : M.Num) (E C X Y : M.Str) : Prop :=
  M.le (M.length C) m∧M.bit s C∧¬M.bit t C∧M.le (M.length X) (M.mul m m)∧
  (∀ u w,strict M u m→strict M w m→
    (row M m u w X↔row M m u w E∧M.bit u C∧¬M.bit w C))∧
  CountAt M (M.mul m m) (M.mul m m) v Y

theorem flow_graph_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s flowGraphFormula↔FlowGraphValid M (n 0) (n 1) (n 2) (s 0) := by
  change (Eval M n s (graphValidFormula false)∧_)↔_
  rw [graph_valid_sem]
  simp only [FlowGraphValid,PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,imp,lt,eq,atRow,addr,bit,free,add,mul,
    Eval,evalTerm,push,row,strict]
  grind

theorem flow_core_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s flowCoreFormula↔FlowCore M (n 0) (n 1) (n 2) (n 3) (s 0) (s 1) (s 2) (s 3) := by
  simp only [flowCoreFormula,flowCoreF,FlowCore,countBitF,countBit,bandF,band,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,imp,lt,le,eq,atRow,addr,bit,free,len,add,mul,succ,one,
    Eval,evalTerm,push,row,suc,strict]
  grind

theorem cut_core_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s cutCoreFormula↔CutCore M (n 0) (n 1) (n 2) (n 3) (s 0) (s 1) (s 2) (s 3) := by
  simp only [cutCoreFormula,cutCoreF,CutCore,CountAt,
    PaperI.NativeFormula.and,PaperI.NativeFormula.iff,PaperI.NativeFormula.not,all,imp,lt,le,eq,atRow,addr,bit,free,len,add,mul,succ,one,
    Eval,evalTerm,push,row,suc,strict]
  grind

def flowValidFormula : Formula := .and flowCoreFormula (.and
  (subBound (fun _=>.var 0) (fun i=>if i=0 then 1 else 2) (countTableFormula false))
  (subBound (fun _=>.var 0) (fun i=>if i=0 then 1 else 3) (countTableFormula true)))

def cutValidFormula : Formula := .and cutCoreFormula
  (subBound (fun _=>.mul (.var 0) (.var 0)) (fun i=>if i=0 then 2 else 3) countRowsFormula)

def residualFormula : Formula :=
  (PaperI.NativeFormula.and (le (len 2) (mul (free 0) (free 0)))
    (all (free 0) fun u=>all (free 0) fun w=>imp (lt u (free 0)) (imp (lt w (free 0))
      (PaperI.NativeFormula.iff (atRow (free 0) u w 2) (residualBitF (free 0) u w 0 1))))) 0

theorem flow_valid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s flowValidFormula↔FlowValid M (n 0) (n 1) (n 2) (n 3) (s 0) (s 1) (s 2) (s 3) := by
  simp only [flowValidFormula,Eval,flow_core_sem,eval_subBound,count_table_sem,subNEnv,subSEnv,Function.comp_def,evalTerm,if_true,if_false,Nat.one_ne_zero,FlowCore,FlowValid]
  tauto

theorem cut_valid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s cutValidFormula↔CutValid M (n 0) (n 1) (n 2) (n 3) (s 0) (s 1) (s 2) (s 3) := by
  simp only [cutValidFormula,Eval,cut_core_sem,eval_subBound,count_rows_formula_sem,subNEnv,subSEnv,Function.comp_def,evalTerm,if_true,if_false,Nat.one_ne_zero,CutCore,CutValid]
  tauto

theorem residual_valid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s residualFormula↔ResidualValid M (n 0) (s 0) (s 1) (s 2) := by
  simp only [residualFormula,residualBitF,ResidualValid,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.iff,PaperI.NativeFormula.not,
    all,imp,lt,le,atRow,addr,bit,free,len,add,mul,Eval,evalTerm,push,row,strict]
  grind

#print axioms flow_graph_sem
#print axioms flow_core_sem
#print axioms cut_core_sem
#print axioms flow_valid_sem
#print axioms cut_valid_sem
#print axioms residual_valid_sem
end
end PaperIII.GraphCert
