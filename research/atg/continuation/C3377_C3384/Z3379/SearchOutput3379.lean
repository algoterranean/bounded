import Shape2997
namespace ATG.PAResearch.Z3379
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

-- Literal .search row geometry, two work tapes and output fields.
def sHeadBase (M:Model)(q n:M.Num):M.Num:=
  M.add (M.add q (num M 2)) (M.add n (num M 2))
def sCellBase (M:Model)(q n T:M.Num):M.Num:=
  M.add (sHeadBase M q n) (M.mul (num M 2) (sc M T))
def sOutBase (M:Model)(q n T:M.Num):M.Num:=
  M.add (sCellBase M q n T) (M.mul (num M 4) (sc M T))
def sRowSize (M:Model)(q n T:M.Num):M.Num:=
  M.add (sOutBase M q n T) (M.mul (num M 2) (sc M T))
def sRowBase (M:Model)(q b n T i:M.Num):M.Num:=
  M.add (M.mul (M.add q (num M 2)) b) (M.mul i (sRowSize M q n T))
def sStateAt (M:Model)(q b n T i s:M.Num):M.Num:=M.add (sRowBase M q b n T i) s
def sInputAt (M:Model)(q b n T i h:M.Num):M.Num:=
  M.add (sRowBase M q b n T i) (M.add (M.add q (num M 2)) h)
def sHeadAt (M:Model)(q b n T i j h:M.Num):M.Num:=
  M.add (sRowBase M q b n T i) (M.add (sHeadBase M q n) (M.add (M.mul j (sc M T)) h))
def sCellAt (M:Model)(q b n T i j x:M.Num):M.Num:=
  M.add (sRowBase M q b n T i) (M.add (sCellBase M q n T)
    (M.mul (num M 2) (M.add (M.mul j (sc M T)) x)))
def sOutLen (M:Model)(q b n T i l:M.Num):M.Num:=
  M.add (sRowBase M q b n T i) (M.add (sOutBase M q n T) l)
def sOutBit (M:Model)(q b n T i j:M.Num):M.Num:=
  M.add (sRowBase M q b n T i) (M.add (sOutBase M q n T) (M.add (sc M T) j))
def sCodeRow (M:Model)(q b r:M.Num):M.Num:=
  M.add (sc M q) (M.mul r (M.add b (num M 12)))
def sAction (M:Model)(q b r j:M.Num):M.Num:=
  M.add (sCodeRow M q b r) (M.add b (M.mul (num M 2) j))

def sOutputShape (M:Model)(q b n T i:M.Num)(W:M.Str):Prop:=
  ∃l,M.le l i∧M.le l T∧
    (∀j,M.le j T→(M.bit (sOutLen M q b n T i j) W↔j=l))∧
    ∀j,M.le j T→M.le l j→¬M.bit (sOutBit M q b n T i j) W

def sShape (M:Model)(q b n T i:M.Num)(W:M.Str):Prop:=
  (∃s,M.le s (sc M q)∧∀j,M.le j (sc M q)→(M.bit (sStateAt M q b n T i j) W↔j=s))∧
  (∃h,M.le h (sc M n)∧∀j,M.le j (sc M n)→(M.bit (sInputAt M q b n T i j) W↔j=h))∧
  (∀j,M.le j (num M 2)→ltI M j (num M 2)→
    (∃p,M.le p i∧M.le p T∧∀r,M.le r T→(M.bit (sHeadAt M q b n T i j r) W↔r=p))∧
    ∀p,M.le p T→∃v,M.le v (num M 2)∧pairAtI M W (sCellAt M q b n T i j p) v)∧
  sOutputShape M q b n T i W

theorem searchShape_exact(M:Model)(q b n T i:M.Num)(E W F:M.Str)
    (hz:∀a,M.add a M.zero=a)(ha:∀a b c,M.add (M.add a b) c=M.add a (M.add b c)):
    Eval M (stepEnvI M q b n T i M.zero) (stringsI M E W F)
      (dynShape .search (free 4) 0)↔sShape M q b n T i W:=by
  simp [dynShape,hotExists,hotAccess,existsN,all,iff,imp,lt,twoBitValue,
    Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynHead,dynCell,dynBase,
    dynState,dynIn,dynFields,rankAddr,dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,
    dynOutLen,dynOutBit,dynT,dynB,dynN,dynQ,dynK,tapes,fields,ltI,
    pairAtI,sc,sShape,sOutputShape,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,
    sStateAt,sInputAt,sHeadAt,sCellAt,sOutLen,sOutBit,
    ← iff_iff_implies_and_implies,and_imp,and_assoc,hz,ha]

def sNextOut (M:Model)(q b n T i r:M.Num)(E W:M.Str):Prop:=
  ∃old,M.le old T∧M.bit (sOutLen M q b n T i old) W∧
  ∃new,M.le new T∧M.bit (sOutLen M q b n T (sc M i) new) W∧
  ∃act,M.le act (num M 2)∧pairAtI M E (sAction M q b r (num M 5)) act∧
    ((act=M.zero∧new=old)∨
     (act≠M.zero∧new=sc M old∧
      (M.bit (sOutBit M q b n T (sc M i) old) W↔act=num M 2)))∧
    ∀j,M.le j T→ltI M j old→
      (M.bit (sOutBit M q b n T i j) W↔M.bit (sOutBit M q b n T (sc M i) j) W)

theorem searchNextOut_exact(M:Model)(q b n T i r:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T i r) (stringsI M E W F)
      (dynNextOutput .search (free 4) (free 5) 0)↔sNextOut M q b n T i r E W:=by
  simp [dynNextOutput,existsN,all,iff,imp,lt,twoBitValue,sameBit,
    Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynAction,dynCodeRow,dynFields,dynBase,
    dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,dynOutLen,dynOutBit,
    dynT,dynB,dynN,dynQ,dynK,tapes,fields,ltI,pairAtI,sc,
    sNextOut,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,sOutLen,sOutBit,sCodeRow,sAction,
    ← iff_iff_implies_and_implies,and_imp,and_assoc]

#print axioms searchShape_exact
#print axioms searchNextOut_exact
end ATG.PAResearch.Z3379
