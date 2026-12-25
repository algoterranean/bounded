import PaperIIIV0MoreArith

/-! Literal relational DFA rows, including nonstandard arithmetic models.
Raw words have a supplied raw length, with trailing zeros allowed. The
promise word (0^a1^b) is read directly by its bounded bit predicate. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def row (M : Model) (m i r : M.Num) (Z : M.Str) : Prop :=
  M.bit (M.add (M.mul i m) r) Z

def OneHot (M : Model) (m i : M.Num) (Z : M.Str) : Prop :=
  ∃ r,strict M r m ∧ row M m i r Z ∧
    ∀ v, strict M v m → row M m i v Z → v=r

def Valid (M : Model) (m s : M.Num) (D0 D1 A : M.Str) : Prop :=
  strict M s m ∧ M.le (M.length D0) (M.mul m m) ∧
    M.le (M.length D1) (M.mul m m) ∧ M.le (M.length A) m ∧
    ∀ i,strict M i m → OneHot M m i D0 ∧ OneHot M m i D1

def RunI (M : Model) (m s h : M.Num) (D0 D1 H : M.Str)
    (χ : M.Num→Prop) : Prop :=
  M.le (M.length H) (M.mul (suc M h) m) ∧
  row M m M.zero s H ∧
  (∀ t,M.le t h → OneHot M m t H) ∧
  ∀ t,strict M t h → ∀ u,strict M u m → ∀ v,strict M v m →
    row M m t u H → row M m (suc M t) v H →
    (χ t → row M m u v D1) ∧ (¬χ t → row M m u v D0)

def Accept (M : Model) (m h : M.Num) (A H : M.Str) : Prop :=
  ∃ r,strict M r m ∧ row M m h r H ∧ M.bit r A

def PHP (M : Model) : Prop := ∀ m : M.Num,∀ Z : M.Str,
  (∀ i,M.le i m → OneHot M m i Z) →
  ∃ i j r, M.le i m ∧ M.le j m ∧ strict M i j ∧ strict M r m ∧ row M m i r Z ∧ row M m j r Z

def PRun (M : Model) (m s a b : M.Num) (D0 D1 H : M.Str) : Prop :=
  RunI M m s (M.add a b) D0 D1 H (fun t=>M.le a t)

def NFin (M : Model) : Prop := ¬∃ m s D0 D1 A,
  Valid M m s D0 D1 A ∧ ∀ a b,M.le a m→M.le b m→∃ H,
    PRun M m s a b D0 D1 H ∧ (Accept M m (M.add a b) A H↔a=b)

def WFin (M : Model) : Prop := ∀ m s D0 D1 A,
  Valid M m s D0 D1 A → ∃ a b H,M.le a m∧M.le b m∧
    PRun M m s a b D0 D1 H∧¬(Accept M m (M.add a b) A H↔a=b)

def addr (m i r : E) : E := add (mul i m) r
def atRow (m i r : E) (Z : Nat) : P := bit (addr m i r) Z

def oneHotF (m i : E) (Z : Nat) : P :=
  existsN m fun r=>and (lt r m) (and (atRow m i r Z)
    (all m fun v=>imp (lt v m) (imp (atRow m i v Z) (eq v r))))

def validF (m s : E) (D0 D1 A : Nat) : P :=
  and (lt s m) (and (le (len D0) (mul m m)) (and (le (len D1) (mul m m))
    (and (le (len A) m)
      (all m fun i=>imp (lt i m) (and (oneHotF m i D0) (oneHotF m i D1))))))

def runF (m s h : E) (D0 D1 H : Nat) (χ : E→P) : P :=
  and (le (len H) (mul (succ h) m))
    (and (atRow m zero s H)
      (and (all h fun t=>oneHotF m t H)
        (all h fun t=>imp (lt t h)
          (all m fun u=>imp (lt u m) (all m fun v=>imp (lt v m)
            (imp (atRow m t u H) (imp (atRow m (succ t) v H)
              (and (imp (χ t) (atRow m u v D1)) (imp (not (χ t)) (atRow m u v D0))))))))))

def acceptF (m h : E) (A H : Nat) : P :=
  existsN m fun r=>and (lt r m) (and (atRow m h r H) (bit r A))

def validFormula : Formula := validF (free 0) (free 1) 0 1 2 0
def pRunFormula : Formula := runF (free 0) (free 1) (add (free 2) (free 3)) 0 1 2 (fun t=>le (free 2) t) 0
def rawRunFormula : Formula := runF (free 0) (free 1) (free 2) 0 1 2 (fun t=>bit t 3) 0
def acceptFormula : Formula := acceptF (free 0) (free 1) 0 1 0

theorem valid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s validFormula ↔ Valid M (n 0) (n 1) (s 0) (s 1) (s 2) := by
  simp only [validFormula,validF,oneHotF,atRow,addr,free,len,lt,le,eq,bit,
    NativeFormula.and,imp,all,existsN,add,mul,Eval,evalTerm,push,Valid,OneHot,row,strict]
  grind

theorem prun_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s pRunFormula ↔ PRun M (n 0) (n 1) (n 2) (n 3) (s 0) (s 1) (s 2) := by
  simp only [pRunFormula,runF,oneHotF,atRow,addr,free,len,lt,le,eq,bit,
    NativeFormula.and,NativeFormula.not,imp,all,existsN,add,mul,succ,zero,one,Eval,evalTerm,push,
    PRun,RunI,OneHot,row,strict,suc]
  grind

theorem rawrun_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s rawRunFormula ↔ RunI M (n 0) (n 1) (n 2) (s 0) (s 1) (s 2) (fun t=>M.bit t (s 3)) := by
  simp only [rawRunFormula,runF,oneHotF,atRow,addr,free,len,lt,le,eq,bit,
    NativeFormula.and,NativeFormula.not,imp,all,existsN,add,mul,succ,zero,one,Eval,evalTerm,push,
    RunI,OneHot,row,strict,suc]
  grind

theorem accept_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s acceptFormula ↔ Accept M (n 0) (n 1) (s 0) (s 1) := by
  simp only [acceptFormula,acceptF,atRow,addr,free,lt,bit,NativeFormula.and,
    existsN,add,mul,Eval,evalTerm,push,Accept,row,strict]
  grind

#print axioms valid_sem
#print axioms prun_sem
#print axioms rawrun_sem
#print axioms accept_sem
end
end PaperI.RelDFA
