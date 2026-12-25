import PaperIDFASyntax
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def phpMatrix : Formula :=
  (imp (all (free 0) fun i=>oneHotF (free 0) i 0)
    (existsN (free 0) fun i=>existsN (free 0) fun j=>existsN (free 0) fun r=>
      NativeFormula.and (lt i j) (NativeFormula.and (lt r (free 0))
        (NativeFormula.and (atRow (free 0) i r 0) (atRow (free 0) j r 0))))) 0

def promiseBounds : FullFormula := .bounded (NativeFormula.and (le (free 1) (free 3)) (le (free 0) (free 3)) 0)
def promiseValid : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 1 else .var 0) (fun i=>if i=0 then 2 else if i=1 then 1 else 0) validFormula)

def promiseRun : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 3 else if i=1 then .var 2 else if i=2 then .var 1 else .var 0)
  (fun i=>if i=0 then 3 else if i=1 then 2 else 0) pRunFormula)

def promiseAccept : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 3 else .add (.var 1) (.var 0))
  (fun i=>if i=0 then 1 else 0) acceptFormula)

def promiseCorrect : FullFormula := .and
  (.implies promiseAccept (.bounded (.eq (.var 1) (.var 0))))
  (.implies (.bounded (.eq (.var 1) (.var 0))) promiseAccept)

def promiseChecked (bad : Bool) : FullFormula :=
  .and promiseRun (if bad then .not promiseCorrect else promiseCorrect)

def PHPFormula : FullFormula := .allN (.allS (.bounded phpMatrix))

def NFinFormula : FullFormula :=
  .not (.someN (.someN (.someS (.someS (.someS
    (.and promiseValid (.allN (.allN (.implies promiseBounds (.someS (promiseChecked false)))))))))))

def WFinFormula : FullFormula :=
  .allN (.allN (.allS (.allS (.allS
    (.implies promiseValid (.someN (.someN (.and promiseBounds (.someS (promiseChecked true))))))))))

theorem php_sentence_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s PHPFormula↔PHP M := by
  simp only [PHPFormula,phpMatrix,Holds,PHP,oneHotF,atRow,addr,free,lt,le,eq,bit,NativeFormula.and,
    imp,all,existsN,add,mul,Eval,evalTerm,push,OneHot,row,strict]
  constructor
  · intro H m Z hRows
    obtain ⟨i,hi,j,hj,r,hr,hij,hr',h1,h2⟩:=H m Z (by
      intro i hi
      obtain ⟨r,hr,hb,hu⟩:=hRows i hi
      exact ⟨r,hr.1,hr,hb,fun v _ hv=>hu v hv⟩)
    exact ⟨i,j,r,hi,hj,hij,hr',h1,h2⟩
  · intro H m Z hRows
    obtain ⟨i,j,r,hi,hj,hij,hr,h1,h2⟩:=H m Z (by
      intro i hi
      obtain ⟨r,_,hr,hb,hu⟩:=hRows i hi
      exact ⟨r,hr,hb,fun v hv=>hu v hv.1 hv⟩)
    exact ⟨i,hi,j,hj,r,hr.1,hij,hr,h1,h2⟩

theorem promiseValid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s promiseValid↔Valid M (n 1) (n 0) (s 2) (s 1) (s 0) := by
  simp only [promiseValid,Holds,eval_subBound,valid_sem]
  rfl

theorem promiseRun_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s promiseRun↔PRun M (n 3) (n 2) (n 1) (n 0) (s 3) (s 2) (s 0) := by
  simp only [promiseRun,Holds,eval_subBound,prun_sem]
  rfl

theorem promiseAccept_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s promiseAccept↔Accept M (n 3) (M.add (n 1) (n 0)) (s 1) (s 0) := by
  simp only [promiseAccept,Holds,eval_subBound,accept_sem]
  rfl

theorem promiseCorrect_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s promiseCorrect↔(Accept M (n 3) (M.add (n 1) (n 0)) (s 1) (s 0)↔n 1=n 0) := by
  unfold promiseCorrect
  simp only [Holds,promiseAccept_sem,Eval,evalTerm]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem promiseChecked_sem (M : Model) (n : NEnv M) (s : SEnv M) (bad : Bool) :
    Holds M n s (promiseChecked bad)↔
    PRun M (n 3) (n 2) (n 1) (n 0) (s 3) (s 2) (s 0)∧
      (if bad then ¬(Accept M (n 3) (M.add (n 1) (n 0)) (s 1) (s 0)↔n 1=n 0)
       else (Accept M (n 3) (M.add (n 1) (n 0)) (s 1) (s 0)↔n 1=n 0)) := by
  cases bad <;> simp only [promiseChecked,if_true,if_false,Bool.false_eq_true,Holds,
    promiseRun_sem,promiseCorrect_sem]

theorem nfin_sentence_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s NFinFormula↔NFin M := by
  simp only [NFinFormula,Holds,promiseValid_sem,promiseChecked_sem,promiseBounds,
    NativeFormula.and,le,free,Eval,evalTerm,push,if_false,Bool.false_eq_true,NFin]
  grind

theorem wfin_sentence_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s WFinFormula↔WFin M := by
  simp only [WFinFormula,Holds,promiseValid_sem,promiseChecked_sem,promiseBounds,
    NativeFormula.and,le,free,Eval,evalTerm,push,if_true,WFin]
  grind

#print axioms promiseValid_sem
#print axioms promiseRun_sem
#print axioms promiseAccept_sem
#print axioms promiseCorrect_sem
#print axioms promiseChecked_sem
#print axioms php_sentence_sem
#print axioms nfin_sentence_sem
#print axioms wfin_sentence_sem
end
end PaperI.RelDFA
