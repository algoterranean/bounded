import PaperIIIGraphFlowSyntax
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def remap4 (a b c d : Nat) : Nat→Nat := fun i=>if i=0 then a else if i=1 then b else if i=2 then c else d

def flowMaxFormula : FullFormula :=
  .allN (.allN (.allN (.allS (.implies
    (.bounded (subBound (fun i=>.var (remap4 2 1 0 0 i)) id flowGraphFormula))
    (.someN (.someS (.someS (.someS (.someS (.someS (.someS
      (.and
       (.bounded (subBound (fun i=>.var (remap4 3 2 1 0 i)) (remap4 6 5 4 3) flowValidFormula))
       (.bounded (subBound (fun i=>.var (remap4 3 2 1 0 i)) (remap4 6 2 1 0) cutValidFormula))))))))))))))

def flowAugFormula : FullFormula :=
  .allN (.allN (.allN (.allN (.allS (.allS (.allS (.allS (.implies
    (.and
      (.bounded (subBound (fun i=>.var (remap4 3 2 1 0 i)) (fun _=>3) flowGraphFormula))
      (.bounded (subBound (fun i=>.var (remap4 3 2 1 0 i)) (remap4 3 2 1 0) flowValidFormula)))
    (.or
      (.someS (.someN (.someS (.and
        (.bounded (subBound (fun _=>.var 4) (remap4 5 4 1 0) residualFormula))
        (.bounded (subBound (fun i=>.var (remap4 4 3 2 0 i)) (remap4 1 0 0 0) simplePathFormula))))))
      (.someS (.someS (.someS (.bounded
        (subBound (fun i=>.var (remap4 3 2 1 0 i)) (remap4 6 2 1 0) cutValidFormula))))))))))))))

theorem flow_max_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s flowMaxFormula↔FlowMax M := by
  simp only [flowMaxFormula,Holds,eval_subBound,flow_graph_sem,flow_valid_sem,cut_valid_sem,
    subNEnv,subSEnv,Function.comp_def,id,evalTerm,push,remap4,if_true,if_false,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,FlowMax]

theorem flow_aug_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s flowAugFormula↔FlowAug M := by
  simp only [flowAugFormula,Holds,eval_subBound,flow_graph_sem,flow_valid_sem,cut_valid_sem,residual_valid_sem,simple_path_sem,
    subNEnv,subSEnv,Function.comp_def,id,evalTerm,push,remap4,if_true,if_false,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,FlowAug]
  grind

#print axioms flow_max_sem
#print axioms flow_aug_sem
end
end PaperIII.GraphCert
