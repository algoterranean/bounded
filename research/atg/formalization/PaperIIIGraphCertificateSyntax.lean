import PaperIDFARect

/-! Paper III prop:graphind(1): actual finite directed/undirected graph
certificate syntax. Graph is a bounded relational adjacency matrix;
vertices 0..m-1, supplied path is an actual simple one-hot time-by-vertex
array, and supplied cut is a bit set closed under all directed edges.
For the undirected case the original graph is symmetric. -/
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3000000

def GraphValid (M : Model) (m s t : M.Num) (E : M.Str) (symmetric : Bool) : Prop :=
  strict M s m∧strict M t m∧M.le (M.length E) (M.mul m m)∧
    (symmetric=true→∀ u v,strict M u m→strict M v m→(row M m u v E↔row M m v u E))

def SimplePath (M : Model) (m s t l : M.Num) (E H : M.Str) : Prop :=
  strict M l m∧M.le (M.length H) (M.mul (suc M l) m)∧
  row M m M.zero s H∧row M m l t H∧
  (∀ i,M.le i l→OneHot M m i H)∧
  (∀ i j r,M.le i l→M.le j l→strict M r m→ row M m i r H→ row M m j r H→i=j)∧
  ∀ i u v,strict M i l→strict M u m→strict M v m→
    row M m i u H→ row M m (suc M i) v H→ row M m u v E

def ClosedCut (M : Model) (m s t : M.Num) (E C : M.Str) : Prop :=
  M.le (M.length C) m∧M.bit s C∧¬M.bit t C∧
    ∀ u v,strict M u m→strict M v m→M.bit u C→ row M m u v E→M.bit v C

def PathOrCut (M : Model) (symmetric : Bool) : Prop :=
  ∀ m s t E,GraphValid M m s t E symmetric→
    (∃ l H,SimplePath M m s t l E H)∨(∃ C,ClosedCut M m s t E C)

def graphValidF (m s t : E) (G : Nat) (symmetric : Bool) : P :=
  PaperI.NativeFormula.and (lt s m) (PaperI.NativeFormula.and (lt t m) (PaperI.NativeFormula.and (le (len G) (mul m m))
    (if symmetric then all m fun u=>all m fun v=>imp (lt u m)
      (imp (lt v m) (PaperI.NativeFormula.iff (atRow m u v G) (atRow m v u G))) else fun _=>.truth)))

def simplePathF (m s t l : E) (G H : Nat) : P :=
  PaperI.NativeFormula.and (lt l m)
    (PaperI.NativeFormula.and (le (len H) (mul (succ l) m))
      (PaperI.NativeFormula.and (atRow m zero s H)
        (PaperI.NativeFormula.and (atRow m l t H)
          (PaperI.NativeFormula.and (all l fun i=>oneHotF m i H)
            (PaperI.NativeFormula.and
              (all l fun i=>all l fun j=>all m fun r=>imp (lt r m)
                (imp (atRow m i r H) (imp (atRow m j r H) (eq i j))))
              (all l fun i=>imp (lt i l) (all m fun u=>all m fun v=>
                imp (lt u m) (imp (lt v m) (imp (atRow m i u H)
                  (imp (atRow m (succ i) v H) (atRow m u v G)))))))))))

def cutF (m s t : E) (G C : Nat) : P :=
  PaperI.NativeFormula.and (le (len C) m) (PaperI.NativeFormula.and (bit s C)
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit t C))
      (all m fun u=>all m fun v=>imp (lt u m) (imp (lt v m)
        (imp (bit u C) (imp (atRow m u v G) (bit v C)))))))

def graphValidFormula (b : Bool) : Formula := graphValidF (free 0) (free 1) (free 2) 0 b 0
def simplePathFormula : Formula := simplePathF (free 0) (free 1) (free 2) (free 3) 0 1 0
def cutFormula : Formula := cutF (free 0) (free 1) (free 2) 0 1 0

theorem graph_valid_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Eval M n s (graphValidFormula b)↔GraphValid M (n 0) (n 1) (n 2) (s 0) b := by
  cases b <;> simp only [graphValidFormula,graphValidF,GraphValid,
    PaperI.NativeFormula.and,PaperI.NativeFormula.iff,lt,le,eq,atRow,addr,bit,free,len,add,mul,
    all,imp,Eval,evalTerm,push,row,strict,if_true,if_false,Bool.false_eq_true] <;> grind

theorem simple_path_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s simplePathFormula↔SimplePath M (n 0) (n 1) (n 2) (n 3) (s 0) (s 1) := by
  simp only [simplePathFormula,simplePathF,SimplePath,oneHotF,OneHot,
    PaperI.NativeFormula.and,lt,le,eq,atRow,addr,bit,free,len,add,mul,zero,one,succ,
    all,existsN,imp,Eval,evalTerm,push,row,suc,strict]
  constructor
  · rintro ⟨hl,hL,hs,ht,hRows,hSimple,hStep⟩
    refine ⟨hl,hL,hs,ht,?_,?_,?_⟩
    · intro i hi
      obtain ⟨r,_,hr,hR,hU⟩:=hRows i hi
      exact ⟨r,hr,hR,fun v hv=>hU v hv.1 hv⟩
    · intro i j r hi hj hr hI hJ
      exact hSimple i hi j hj r hr.1 hr hI hJ
    · intro i u v hi hu hv hU hV
      exact hStep i hi.1 hi u hu.1 v hv.1 hu hv hU hV
  · rintro ⟨hl,hL,hs,ht,hRows,hSimple,hStep⟩
    refine ⟨hl,hL,hs,ht,?_,?_,?_⟩
    · intro i hi
      obtain ⟨r,hr,hR,hU⟩:=hRows i hi
      exact ⟨r,hr.1,hr,hR,fun v _ hv=>hU v hv⟩
    · intro i hi j hj r _ hr hI hJ
      exact hSimple i j r hi hj hr hI hJ
    · intro i _ hi u _ v _ hu hv hU hV
      exact hStep i u v hi hu hv hU hV

theorem cut_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s cutFormula↔ClosedCut M (n 0) (n 1) (n 2) (s 0) (s 1) := by
  simp only [cutFormula,cutF,ClosedCut,PaperI.NativeFormula.and,PaperI.NativeFormula.not,lt,le,eq,atRow,addr,bit,
    free,len,add,mul,all,imp,Eval,evalTerm,push,row,strict]
  grind

def graphValidFull (b : Bool) : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else .var 0) id (graphValidFormula b))

def simplePathFull : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 3 else if i=1 then .var 2 else if i=2 then .var 1 else .var 0)
  (fun i=>if i=0 then 1 else 0) simplePathFormula)

def cutFull : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else .var 0)
  (fun i=>if i=0 then 1 else 0) cutFormula)

def pathOrCutFormula (b : Bool) : FullFormula := .allN (.allN (.allN (.allS (.implies
  (graphValidFull b) (.or (.someN (.someS simplePathFull)) (.someS cutFull))))))

theorem graph_valid_full_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Holds M n s (graphValidFull b)↔GraphValid M (n 2) (n 1) (n 0) (s 0) b := by
  simp only [graphValidFull,Holds,eval_subBound,graph_valid_sem]
  rfl

theorem simple_path_full_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s simplePathFull↔SimplePath M (n 3) (n 2) (n 1) (n 0) (s 1) (s 0) := by
  simp only [simplePathFull,Holds,eval_subBound,simple_path_sem]
  rfl

theorem cut_full_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s cutFull↔ClosedCut M (n 2) (n 1) (n 0) (s 1) (s 0) := by
  simp only [cutFull,Holds,eval_subBound,cut_sem]
  rfl

theorem path_or_cut_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Holds M n s (pathOrCutFormula b)↔PathOrCut M b := by
  simp only [pathOrCutFormula,Holds,graph_valid_full_sem,simple_path_full_sem,cut_full_sem,PathOrCut,push]

#print axioms graph_valid_sem
#print axioms simple_path_sem
#print axioms cut_sem
#print axioms graph_valid_full_sem
#print axioms simple_path_full_sem
#print axioms cut_full_sem
#print axioms path_or_cut_sem
end
end PaperIII.GraphCert
