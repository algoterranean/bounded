import DynamicWork2957
namespace ATG.PAResearch.NativeControl2957
open ATG.PAResearch.NativeDynamic2957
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


def inputEnvI (M:Model)(q b n T i r h:M.Num):NEnv M
  | 0=>q | 1=>b | 2=>n | 3=>T | 4=>i | 5=>r | _=>h

theorem dynNextStateExact (M:Model)(q b n T i r:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T i r) (stringsI M E W F)
      (dynNextState .decision (free 4) (free 5) 0)↔nextStateI M q b n T i r E W:=by
  simp [dynNextState,existsN,all,iff,imp,lt,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,add,mul,zero,one,succ,numeral,evalNumeral,push,
    dynCodeRow,dynState,dynBase,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,
    dynT,dynB,dynN,dynQ,dynK,dynRankSize,rankAddr,tapes,fields,
    nextStateI,stateAtI,codeRowI,rowBaseI,rowSizeI,ltI,sc,← iff_iff_implies_and_implies]

theorem dynNextInputExact (M:Model)(q b n T i r h:M.Num)(E W F:M.Str):
    Eval M (inputEnvI M q b n T i r h) (stringsI M E W F)
      (dynNextInput .decision (free 4) (free 5) (free 6) 0)↔nextInputI M q b n T i r h E W:=by
  simp [dynNextInput,existsN,twoBitValue,inputMoveRelation,leftMove,lt,
    Eval,evalTerm,inputEnvI,stringsI,free,eq,le,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,evalNumeral,push,dynAction,
    dynCodeRow,dynK,dynFields,dynIn,dynBase,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,
    dynT,dynB,dynN,dynQ,dynRankSize,tapes,fields,nextInputI,inputAtI,inputMoveI,
    pairAtI,actionAtI,codeRowI,rowBaseI,rowSizeI,ltI,sc]

#print axioms dynNextStateExact
#print axioms dynNextInputExact
end ATG.PAResearch.NativeControl2957
