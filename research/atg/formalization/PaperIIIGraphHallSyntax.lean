import PaperIIIGraphHall
import PaperIIIGraphMatchingMod
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def orderedF (m k : E) (U : Nat) : P :=
  PaperI.NativeFormula.and (le (len U) (mul k m))
   (PaperI.NativeFormula.and (all k fun i=>imp (lt i k) (oneHotF m i U))
    (all k fun i=>all k fun j=>all m fun u=>all m fun v=>imp (lt i k)
      (imp (lt j k) (imp (lt i j) (imp (lt u m) (imp (lt v m)
      (imp (atRow m i u U) (imp (atRow m j v U) (lt u v)))))))))

def memberF (m k u : E) (U : Nat) : P :=
  existsN k fun i=>PaperI.NativeFormula.and (lt i k) (atRow m i u U)

def hallPremisesF (t k l : E) (G U W : Nat) : P :=
  let m:=succ t
  PaperI.NativeFormula.and (orderedF m k U)
   (PaperI.NativeFormula.and (orderedF m l W)
    (PaperI.NativeFormula.and
      (all m fun u=>imp (lt u m) (imp (memberF m k u U) (lt u t)))
      (PaperI.NativeFormula.and
        (all m fun v=>imp (lt v m) (imp (memberF m l v W) (PaperI.NativeFormula.not (eq v zero))))
        (all t fun u=>all t fun v=>imp (lt u t) (imp (lt zero v)
          (imp (memberF m k u U) (imp (atRow m u v G) (memberF m l v W))))))))

def matchValidF (t : E) (G A : Nat) : P :=
  let m:=succ t
  PaperI.NativeFormula.and (le (len A) (mul m m))
   (PaperI.NativeFormula.and
    (all t fun u=>imp (lt u t) (existsN t fun v=>PaperI.NativeFormula.and (lt zero v) (atRow m u v A)))
    (PaperI.NativeFormula.and
      (all t fun u=>all t fun v=>imp (lt u t) (imp (atRow m u v A)
        (PaperI.NativeFormula.and (PaperI.NativeFormula.not (eq v zero)) (atRow m u v G))))
      (PaperI.NativeFormula.and
        (all t fun u=>all t fun v=>all t fun w=>imp (lt u t)
          (imp (atRow m u v A) (imp (atRow m u w A) (eq v w))))
        (all t fun u=>all t fun w=>all t fun v=>imp (lt u t) (imp (lt w t)
          (imp (atRow m u v A) (imp (atRow m w v A) (eq u w))))))))

def hallPremisesFormula : Formula := hallPremisesF (free 2) (free 1) (free 0) 2 1 0 0
def matchValidFormula : Formula := matchValidF (free 0) 1 0 0

def HallPremises (M : Model) (t k l : M.Num) (E U W : M.Str) : Prop :=
    Ordered M (suc M t) k U∧Ordered M (suc M t) l W∧
    (∀ u,strict M u (suc M t)→Member M (suc M t) k u U→strict M u t)∧
    (∀ v,strict M v (suc M t)→Member M (suc M t) l v W→v≠M.zero)∧
    (∀ u v,strict M u t→strict M M.zero v→M.le v t→Member M (suc M t) k u U→
      row M (suc M t) u v E→Member M (suc M t) l v W)

theorem hall_premises_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s hallPremisesFormula↔HallPremises M (n 2) (n 1) (n 0) (s 2) (s 1) (s 0) := by
  simp only [hallPremisesFormula,hallPremisesF,orderedF,memberF,oneHotF,HallPremises,Ordered,Member,OneHot,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,existsN,imp,le,lt,eq,atRow,addr,bit,free,len,add,mul,succ,one,zero,
    Eval,evalTerm,push,row,suc,strict]
  constructor
  · rintro ⟨⟨hLU,hU,hOrdU⟩,⟨hLW,hW,hOrdW⟩,hLeft,hRight,hNbr⟩
    refine ⟨⟨hLU,?_,?_⟩,⟨hLW,?_,?_⟩,?_,?_,?_⟩
    · intro i hi
      obtain ⟨r,_,hr,hR,hUni⟩:=hU i hi.1 hi
      exact ⟨r,hr,hR,fun v hv=>hUni v hv.1 hv⟩
    · intro i j u v hi hj hij hu hv hI hJ
      exact hOrdU i hi.1 j hj.1 u hu.1 v hv.1 hi hj hij hu hv hI hJ
    · intro i hi
      obtain ⟨r,_,hr,hR,hUni⟩:=hW i hi.1 hi
      exact ⟨r,hr,hR,fun v hv=>hUni v hv.1 hv⟩
    · intro i j u v hi hj hij hu hv hI hJ
      exact hOrdW i hi.1 j hj.1 u hu.1 v hv.1 hi hj hij hu hv hI hJ
    · intro u hu hM
      obtain ⟨i,hi,hI⟩:=hM
      exact hLeft u hu.1 hu ⟨i,hi.1,hi,hI⟩
    · intro v hv hM
      obtain ⟨i,hi,hI⟩:=hM
      exact hRight v hv.1 hv ⟨i,hi.1,hi,hI⟩
    · intro u v hu hv hvT hM hE
      obtain ⟨i,hi,hI⟩:=hM
      obtain ⟨j,_,hj,hJ⟩:=hNbr u hu.1 v hvT hu hv ⟨i,hi.1,hi,hI⟩ hE
      exact ⟨j,hj,hJ⟩
  · rintro ⟨⟨hLU,hU,hOrdU⟩,⟨hLW,hW,hOrdW⟩,hLeft,hRight,hNbr⟩
    refine ⟨⟨hLU,?_,?_⟩,⟨hLW,?_,?_⟩,?_,?_,?_⟩
    · intro i _ hi
      obtain ⟨r,hr,hR,hUni⟩:=hU i hi
      exact ⟨r,hr.1,hr,hR,fun v _ hv=>hUni v hv⟩
    · intro i _ j _ u _ v _ hi hj hij hu hv hI hJ
      exact hOrdU i j u v hi hj hij hu hv hI hJ
    · intro i _ hi
      obtain ⟨r,hr,hR,hUni⟩:=hW i hi
      exact ⟨r,hr.1,hr,hR,fun v _ hv=>hUni v hv⟩
    · intro i _ j _ u _ v _ hi hj hij hu hv hI hJ
      exact hOrdW i j u v hi hj hij hu hv hI hJ
    · rintro u _ hu ⟨i,_,hi,hI⟩
      exact hLeft u hu ⟨i,hi,hI⟩
    · rintro v _ hv ⟨i,_,hi,hI⟩
      exact hRight v hv ⟨i,hi,hI⟩
    · rintro u _ v hvT hu hv ⟨i,_,hi,hI⟩ hE
      obtain ⟨j,hj,hJ⟩:=hNbr u v hu hv hvT ⟨i,hi,hI⟩ hE
      exact ⟨j,hj.1,hj,hJ⟩

theorem match_valid_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s matchValidFormula↔MatchValid M (n 0) (s 1) (s 0) := by
  simp only [matchValidFormula,matchValidF,MatchValid,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,all,existsN,imp,le,lt,eq,atRow,addr,bit,free,len,add,mul,succ,one,zero,
    Eval,evalTerm,push,row,suc,strict]
  grind

def hallConditionFull : FullFormula :=
  .allN (.allN (.allS (.allS (.implies (.bounded hallPremisesFormula) (.bounded (le (free 1) (free 0) 0))))))

def matchingFull : FullFormula := .someS (.bounded matchValidFormula)
def violatingFull : FullFormula :=
  .someN (.someN (.someS (.someS (.and (.bounded hallPremisesFormula)
    (.not (.bounded (le (free 1) (free 0) 0)))))))

def hallFormula (alternative : Bool) : FullFormula :=
  .allN (.allS (.implies (.bounded (le (len 0) (mul (succ (free 0)) (succ (free 0))) 0))
    (if alternative then .or matchingFull violatingFull else .implies hallConditionFull matchingFull)))

theorem hall_condition_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s hallConditionFull↔HallCondition M (n 0) (s 0) := by
  simp only [hallConditionFull,Holds,hall_premises_sem,push,Eval,evalTerm,le,free,HallCondition,HallPremises]
  grind

theorem matching_full_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s matchingFull↔∃ A,MatchValid M (n 0) (s 0) A := by
  simp only [matchingFull,Holds,match_valid_sem,push]

theorem violation_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s violatingFull↔¬HallCondition M (n 0) (s 0) := by
  simp only [violatingFull,Holds,hall_premises_sem,push,Eval,evalTerm,le,free,HallCondition,HallPremises]
  push_neg
  grind

theorem hall_formula_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Holds M n s (hallFormula b)↔
      ∀ t E,M.le (M.length E) (M.mul (suc M t) (suc M t))→
        HallCondition M t E→∃ A,MatchValid M t E A := by
  cases b <;> simp only [hallFormula,Holds,hall_condition_sem,matching_full_sem,violation_sem,
    push,Eval,evalTerm,le,len,free,mul,succ,add,one,suc,if_true,if_false,Bool.false_eq_true] <;> grind

#print axioms hall_premises_sem
#print axioms match_valid_sem
#print axioms hall_condition_sem
#print axioms matching_full_sem
#print axioms violation_sem
#print axioms hall_formula_sem
end
end PaperIII.GraphCert
