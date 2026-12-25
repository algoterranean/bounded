import PaperIIINativePlanFormula
import PaperIIINativeStateEdge

namespace ATGPaperIIINativeFieldFormula
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan ATGPaperIIINativePlanFormula
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

def constantField (extra p : E) (truth : P) : P :=
  and (eq extra zero) (iff (eq p zero) truth)
def copyField (extra y p : E) : P := eq extra (succ (pairE y p))

def workHeadField (q n T y p extra tape head : E) : P :=
  existsN T fun j=>and (eq y (hCol q n T tape j)) (constantField extra p (eq j head))

def workCellField (q n T y p extra tape old write : E) : P :=
  existsN T fun j=>existsN one fun k=>
    and (eq y (add (cCol q n T tape j) k))
      (or (and (eq j old)
        (constantField extra p (or (and (eq k zero) (eq write (numeral 2)))
                                  (and (eq k one) (eq write one)))))
        (and (PaperI.NativeFormula.not (eq j old)) (copyField extra y p)))

def outBitField (q n T y p extra old new emit : E) : P :=
  existsN T fun j=>and (eq y (add (cOut q n T) (add (succ T) j)))
    (or (and (lt j old) (copyField extra y p))
      (or (and (eq j old) (and (PaperI.NativeFormula.not (eq emit zero))
        (constantField extra p (eq emit (numeral 2)))))
        (and (le new j) (constantField extra p (fun _=>.falsum)))))

/-- Every actual physical field: control, input, the two work heads,
    both two-bit work tapes, output length and output data. For untouched
    data bits the optional read is exactly the original physical coordinate. -/
def fieldTerm (q n T y p extra : E) (S : SelectorE) (P : PlanE) : PaperI.NativeFormula.P :=
  or (and (le y (succ q)) (constantField extra p (eq y P.rule.dest)))
    (or (existsN (succ n) fun j=>and (eq y (add (add q (numeral 2)) j))
      (constantField extra p (eq j P.h)))
      (or (workHeadField q n T y p extra zero P.h0)
        (or (workHeadField q n T y p extra one P.h1)
          (or (workCellField q n T y p extra zero S.h0 P.rule.w0)
            (or (workCellField q n T y p extra one S.h1 P.rule.w1)
              (or (existsN T fun j=>and (eq y (add (cOut q n T) j))
                (constantField extra p (eq j P.l)))
                (outBitField q n T y p extra S.l P.l P.rule.emit)))))))

def Const (M : Model) (extra p : M.Num) (truth : Prop) : Prop :=
  extra=M.zero ∧ (p=M.zero ↔ truth)
def Copy (M : Model) (extra y p : M.Num) : Prop := extra=extraKey M y p

def WorkHead (M : Model) (q n T y p extra tape head : M.Num) : Prop :=
  ∃ j,M.le j T ∧ y=headCol M q n T tape j ∧ Const M extra p (j=head)

def WorkCell (M : Model) (q n T y p extra tape old write : M.Num) : Prop :=
  ∃ j,M.le j T ∧ ∃ k,M.le k M.one ∧ y=M.add (cellCol M q n T tape j) k ∧
    ((j=old ∧ Const M extra p ((k=M.zero ∧ write=nv M 2) ∨ (k=M.one ∧ write=M.one))) ∨
      (j≠old ∧ Copy M extra y p))

def OutBit (M : Model) (q n T y p extra old new emit : M.Num) : Prop :=
  ∃ j,M.le j T ∧ y=outBitCol M q n T j ∧
    ((strict M j old ∧ Copy M extra y p) ∨
      (j=old ∧ emit≠M.zero ∧ Const M extra p (emit=nv M 2)) ∨
      (M.le new j ∧ Const M extra p False))

def FieldPlan (M : Model) (q n T y p extra : M.Num) (S : Selector M) (P : Plan M) : Prop :=
  (M.le y (suc M q) ∧ Const M extra p (y=P.rule.dest)) ∨
  (∃ j,M.le j (suc M n) ∧ y=inCol M q j ∧ Const M extra p (j=P.h)) ∨
  WorkHead M q n T y p extra M.zero P.h0 ∨
  WorkHead M q n T y p extra M.one P.h1 ∨
  WorkCell M q n T y p extra M.zero S.h0 P.rule.w0 ∨
  WorkCell M q n T y p extra M.one S.h1 P.rule.w1 ∨
  (∃ j,M.le j T ∧ y=outLenCol M q n T j ∧ Const M extra p (j=P.l)) ∨
  OutBit M q n T y p extra S.l P.l P.rule.emit


def fieldFormula : Formula :=
  fieldTerm (free 0) (free 1) (free 2) (free 3) (free 4) (free 5)
    ⟨zero,zero,free 6,free 7,free 8,zero,zero,zero⟩
    ⟨⟨free 9,free 10,free 11,zero,zero,zero,free 12⟩,free 13,free 14,free 15,free 16⟩ 0

def fieldEnv {M : Model} (q n T y p extra : M.Num) (S : Selector M) (P : Plan M) : NEnv M :=
  fun j=>if j=0 then q else if j=1 then n else if j=2 then T else if j=3 then y
    else if j=4 then p else if j=5 then extra else if j=6 then S.h0 else if j=7 then S.h1
    else if j=8 then S.l else if j=9 then P.rule.dest else if j=10 then P.rule.w0 else if j=11 then P.rule.w1
    else if j=12 then P.rule.emit else if j=13 then P.h else if j=14 then P.h0
    else if j=15 then P.h1 else P.l

theorem fieldFormula_sem (M : Model) (q n T y p extra : M.Num) (S : Selector M) (P : Plan M) (s : SEnv M) :
    Eval M (fieldEnv q n T y p extra S P) s fieldFormula ↔ FieldPlan M q n T y p extra S P := by
  simp only [fieldFormula,fieldTerm,fieldEnv,workHeadField,workCellField,outBitField,
    constantField,copyField,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    iff,imp,existsN,eq,lt,le,zero,one,succ,add,mul,numeral,free,Eval,evalTerm,push,evalNatTerm_generic,
    pairE,pairT_model,cHead,cCell,cCol,cOut,hCol]
  simp only [FieldPlan,WorkHead,WorkCell,OutBit,Const,Copy,extraKey,literalKey,headCol,headBaseM,
    cellCol,cellBaseM,outBaseM,outLenCol,outBitCol,inCol,suc,iff_iff_implies_and_implies]
  simp
  exact ⟨id,id⟩

end ATGPaperIIINativeFieldFormula
#print axioms ATGPaperIIINativeFieldFormula.fieldFormula_sem
