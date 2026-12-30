import FrameExtract3021
namespace ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def initialI3029(M:Model)(q b n T:M.Num)(W:M.Str):Prop:=
  M.bit (stateAtI M q b n T M.zero M.zero) W∧
  M.bit (inputAtI M q b n T M.zero M.zero) W∧
  ∀j,M.le j (num M 5)→ltI M j (num M 5)→
    M.bit (headAtI M q b n T M.zero j M.zero) W∧
    ∀p,M.le p T→pairAtI M W (cellAtI M q b n T M.zero j p) M.zero

theorem initialExact3029(M:Model)(q b n T:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F)
      (dynInitial .decision 0)↔initialI3029 M q b n T W:=by
  simp [dynInitial,existsN,all,iff,imp,lt,twoBitValue,
    Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynHead,dynCell,dynBase,
    dynState,dynIn,dynFields,rankAddr,dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,
    dynT,dynB,dynN,dynQ,dynK,tapes,fields,ltI,rowSizeI,rowBaseI,headAtI,
    cellAtI,pairAtI,sc,stateAtI,inputAtI,initialI3029,← iff_iff_implies_and_implies,and_imp,and_assoc]

#print axioms initialExact3029
end ATG.PAResearch.NativeDynamic2957
