import DynamicWork2957
namespace ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def stateAtI (M:Model)(q b n T i s:M.Num):M.Num:=M.add (rowBaseI M q b n T i) s
def inputAtI (M:Model)(q b n T i h:M.Num):M.Num:=
  M.add (rowBaseI M q b n T i) (M.add (M.add q (num M 2)) h)
def scanRowI (M:Model)(s a w0 w1 w2 w3 w4:M.Num):M.Num:=
  M.add (M.mul s (num M 972))
    (M.add (M.mul (num M 3)
      (M.add (M.mul (num M 3)
        (M.add (M.mul (num M 3)
          (M.add (M.mul (num M 3)
            (M.add (M.mul (num M 3) a) w0)) w1)) w2)) w3)) w4)

def inputSymbolI (M:Model)(n h a:M.Num)(F:M.Str):Prop:=
  (h=M.zero∧a=M.zero)∨(h=sc M n∧a=num M 3)∨
  ∃j,M.le j n∧ltI M j n∧h=sc M j∧
    ((¬M.bit j F∧a=M.one)∨(M.bit j F∧a=num M 2))
def readI (M:Model)(q b n T i j a:M.Num)(W:M.Str):Prop:=
  ∃h,M.le h T∧M.bit (headAtI M q b n T i j h) W∧
      pairAtI M W (cellAtI M q b n T i j h) a
def nextStateI (M:Model)(q b n T i r:M.Num)(E W:M.Str):Prop:=
  ∃s,M.le s (sc M q)∧M.bit (stateAtI M q b n T (sc M i) s) W∧
    ∀j,M.le j b→ltI M j b→
      (M.bit (M.add (codeRowI M q b r) j) E↔M.bit (M.add (M.mul s b) j) W)
def inputMoveI (M:Model)(old new act limit:M.Num):Prop:=
  (act=M.zero∧((old=M.zero∧new=M.zero)∨old=sc M new))∨
  (act=M.one∧old=new)∨(act=num M 2∧
    ((old=limit∧new=old)∨(ltI M old limit∧new=sc M old)))
def nextInputI (M:Model)(q b n T i r h:M.Num)(E W:M.Str):Prop:=
  ∃a,M.le a (num M 2)∧pairAtI M E (actionAtI M q b r (num M 5)) a∧
    ∃new,M.le new (sc M n)∧M.bit (inputAtI M q b n T (sc M i) new) W∧
      inputMoveI M h new a (sc M n)

def liveI (M:Model)(q b n T i s:M.Num)(E W F:M.Str):Prop:=
  ∃h,M.le h (sc M n)∧M.bit (inputAtI M q b n T i h) W∧
  ∃a,M.le a (num M 3)∧inputSymbolI M n h a F∧
  ∃w0,M.le w0 (num M 2)∧
  ∃w1,M.le w1 (num M 2)∧
  ∃w2,M.le w2 (num M 2)∧
  ∃w3,M.le w3 (num M 2)∧
  ∃w4,M.le w4 (num M 2)∧
    (readI M q b n T i (num M 0) w0 W∧readI M q b n T i (num M 1) w1 W∧
     readI M q b n T i (num M 2) w2 W∧readI M q b n T i (num M 3) w3 W∧
     readI M q b n T i (num M 4) w4 W)∧
    let r:=scanRowI M s a w0 w1 w2 w3 w4
    nextStateI M q b n T i r E W∧nextInputI M q b n T i r h E W∧
    workI M q b n T i r E W

def wholeRowSizeI (M:Model)(q n T:M.Num):M.Num:=M.add (rowSizeI M q n T) M.zero

def stepI (M:Model)(q b n T i:M.Num)(E W F:M.Str):Prop:=
  ∃s,M.le s (sc M q)∧M.bit (stateAtI M q b n T i s) W∧
  (ltI M s q→liveI M q b n T i s E W F)∧
  (M.le q s→∀j,M.le j (wholeRowSizeI M q n T)→ltI M j (wholeRowSizeI M q n T)→
    (M.bit (M.add (rowBaseI M q b n T i) j) W↔
       M.bit (M.add (rowBaseI M q b n T (sc M i)) j) W))

-- Exact all-model interpretation of the actual complete old transition.
-- All five work trits explicitly quantified, exact rank and row layout,
-- live transition plus terminal freeze. No external Nat model theorem.
theorem dynStepExact (M:Model)(q b n T i:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T i M.zero) (stringsI M E W F)
      (dynStep .decision (free 4) 0)↔stepI M q b n T i E W F:=by
  simp [dynStep,dynLiveStep,withDigits,dynScanRow,scans,dynReadWork,fixedConj,
    List.range,List.range.loop,List.foldl,List.getD, dynNextState,dynNextInput,dynNextWork,
    dynNextOutput,dynInputSymbol,existsN,all,iff,imp,lt,twoBitValue,sameBit,
    moveRelation,leftMove,inputMoveRelation,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynAction,dynCodeRow,dynHead,dynCell,dynBase,
    dynState,dynIn,dynFields,rankAddr,dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,
    dynT,dynB,dynN,dynQ,dynK,tapes,fields,workI,workUpdateI,ltI,rowSizeI,rowBaseI,headAtI,
    cellAtI,codeRowI,actionAtI,pairAtI,moveI,sc,← iff_iff_implies_and_implies,
    stepI,liveI,scanRowI,inputSymbolI,readI,nextStateI,nextInputI,inputMoveI,
    stateAtI,inputAtI,wholeRowSizeI, List.getD_eq_getElem?_getD,and_imp,and_assoc]

#print axioms dynStepExact
end ATG.PAResearch.NativeDynamic2957
