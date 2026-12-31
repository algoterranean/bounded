import SearchOutput3379
namespace ATG.PAResearch.Z3379
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def sScanRow(M:Model)(s a w0 w1:M.Num):M.Num:=
  M.add (M.mul s (num M 36))
    (M.add (M.mul (num M 3) (M.add (M.mul (num M 3) a) w0)) w1)
def sRead(M:Model)(q b n T i j a:M.Num)(W:M.Str):Prop:=
  ∃h,M.le h T∧M.bit (sHeadAt M q b n T i j h) W∧
    pairAtI M W (sCellAt M q b n T i j h) a
def sNextState(M:Model)(q b n T i r:M.Num)(E W:M.Str):Prop:=
  ∃s,M.le s (sc M q)∧M.bit (sStateAt M q b n T (sc M i) s) W∧
    ∀j,M.le j b→ltI M j b→
      (M.bit (M.add (sCodeRow M q b r) j) E↔M.bit (M.add (M.mul s b) j) W)
def sNextInput(M:Model)(q b n T i r h:M.Num)(E W:M.Str):Prop:=
  ∃a,M.le a (num M 2)∧pairAtI M E (sAction M q b r (num M 2)) a∧
    ∃new,M.le new (sc M n)∧M.bit (sInputAt M q b n T (sc M i) new) W∧
      inputMoveI M h new a (sc M n)
def sWorkUpdate (M:Model)(q b n T i j old wr:M.Num)(W:M.Str):Prop:=
  ∀x,M.le x T→
    (x=old→pairAtI M W (sCellAt M q b n T (sc M i) j x) wr)∧
    (x≠old→(M.bit (sCellAt M q b n T i j x) W↔M.bit (sCellAt M q b n T (sc M i) j x) W)∧
      (M.bit (sc M (sCellAt M q b n T i j x)) W↔M.bit (sc M (sCellAt M q b n T (sc M i) j x)) W))
def sNextWork(M:Model)(q b n T i r:M.Num)(E W:M.Str):Prop:=
  ∀j,M.le j (num M 2)→ltI M j (num M 2)→
    ∃old,M.le old T∧M.bit (sHeadAt M q b n T i j old) W∧
    ∃new,M.le new T∧M.bit (sHeadAt M q b n T (sc M i) j new) W∧
    ∃wr,M.le wr (num M 2)∧pairAtI M E (sAction M q b r j) wr∧
    ∃mv,M.le mv (num M 2)∧pairAtI M E (sAction M q b r (M.add (sc M (num M 2)) j)) mv∧
    moveI M old new mv∧sWorkUpdate M q b n T i j old wr W

def sLive(M:Model)(q b n T i s:M.Num)(E W F:M.Str):Prop:=
  ∃h,M.le h (sc M n)∧M.bit (sInputAt M q b n T i h) W∧
  ∃a,M.le a (num M 3)∧inputSymbolI M n h a F∧
  ∃w0,M.le w0 (num M 2)∧
  ∃w1,M.le w1 (num M 2)∧
    (sRead M q b n T i (num M 0) w0 W∧sRead M q b n T i (num M 1) w1 W)∧
    let r:=sScanRow M s a w0 w1
    sNextState M q b n T i r E W∧sNextInput M q b n T i r h E W∧
      sNextWork M q b n T i r E W∧sNextOut M q b n T i r E W
def sStep(M:Model)(q b n T i:M.Num)(E W F:M.Str):Prop:=
  ∃s,M.le s (sc M q)∧M.bit (sStateAt M q b n T i s) W∧
    (ltI M s q→sLive M q b n T i s E W F)∧
    (M.le q s→∀j,M.le j (sRowSize M q n T)→ltI M j (sRowSize M q n T)→
      (M.bit (M.add (sRowBase M q b n T i) j) W↔
       M.bit (M.add (sRowBase M q b n T (sc M i)) j) W))

theorem searchStep_exact(M:Model)(q b n T i:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T i M.zero) (stringsI M E W F)
      (dynStep .search (free 4) 0)↔sStep M q b n T i E W F:=by
  simp [dynStep,dynLiveStep,withDigits,dynScanRow,scans,dynReadWork,fixedConj,
    List.range,List.range.loop,List.foldl,List.getD, dynNextState,dynNextInput,dynNextWork,
    dynNextOutput,dynInputSymbol,existsN,all,iff,imp,lt,twoBitValue,sameBit,
    moveRelation,leftMove,inputMoveRelation,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynAction,dynCodeRow,dynHead,dynCell,dynBase,
    dynState,dynIn,dynFields,rankAddr,dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,
    dynOutLen,dynOutBit,dynT,dynB,dynN,dynQ,dynK,tapes,fields,ltI,pairAtI,moveI,sc,
    inputSymbolI,inputMoveI,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,sStateAt,sInputAt,sHeadAt,
    sCellAt,sOutLen,sOutBit,sCodeRow,sAction,sNextOut,
    sScanRow,sRead,sNextState,sNextInput,sWorkUpdate,sNextWork,sLive,sStep,
    ← iff_iff_implies_and_implies,List.getD_eq_getElem?_getD,and_imp,and_assoc]

theorem searchInitial_output_zero(M:Model)(q b n T:M.Num)(E W F:M.Str)
    (h:Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F)
      (dynInitial .search 0)):
    M.bit (sOutLen M q b n T M.zero M.zero) W:=by
  simp [dynInitial,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynOutLen,dynBase,dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,
    dynT,dynB,dynN,dynQ,dynK,tapes,fields,sc,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,sOutLen,
    existsN,all,imp,lt,twoBitValue,dynState,dynIn,dynHead,dynCell] at h ⊢
  exact h.2.2.2

#print axioms searchStep_exact
#print axioms searchInitial_output_zero
end ATG.PAResearch.Z3379
