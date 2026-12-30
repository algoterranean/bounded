import LiteralOwner3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- [r0,i,L,start,p,s,h,row,F,N,x,u,v]
def delimTimeTerm3117:PATerm:=.add (.var 3) (.var 1)
def delimPhaseD3117(m:Nat):DFormula:=
  phaseApp3101 (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
    (.succ (.mul (nTerm3101 3) delimTimeTerm3117)) (nTerm3101 (base m))
    .zero (nTerm3101 1) (nTerm3101 3)

def openDelimD3117(first:Bool):DFormula:=
  dand (windowApp3101 .zero (.var 1) (.var 3) (.var 2) (.var 9) (.var 8))
    (dand (guardBool3109 first (.eq delimTimeTerm3117 .zero))
      (delimPhaseD3117 (if first then 0 else 1)))

def closeDelimD3117(sat:Bool):DFormula:=
  dand (windowApp3101 (nTerm3101 1) (.var 1) (.var 3) (.var 2) (.var 9) (.var 8))
    (dand (guardBool3109 sat (prefixHitApp3101 (.var 1) (.var 10) (.var 3) (.var 2) (.var 9) (.var 8)))
      (delimPhaseD3117 (clauseMode3077 sat)))

def delimOwnerD3117:DFormula:=
  .ex (.ex (.ex (.ex
    (dand (clauseApp3109 (.var 3) (.var 2) (.var 9) (.var 8))
      (dand (chronoApp3101 (.var 0) delimTimeTerm3117 (.var 11) (.var 12))
        (dor (boolCases3109 openDelimD3117) (boolCases3109 closeDelimD3117)))))))

def delimPhaseRel3117(p s h row r0 t:A.α)(m:Nat):Prop:=
  phaseGraph3101 A p s h row r0 (A.succ (A.mul (num M 3) t)) (num M (base m))
    A.zero (num M 1) (num M 3)

def delimModesRel3117(p s h row F N x start L i r0:A.α):Prop:=
  (∃first:Bool,
    RawWindowCode M (GlobalRawCode M F N) start L i A.zero ∧
    (first=true↔A.add start i=A.zero)∧
    delimPhaseRel3117 A P p s h row r0 (A.add start i) (if first then 0 else 1))∨
  (∃sat:Bool,
    RawWindowCode M (GlobalRawCode M F N) start L i (oneA A)∧
    (sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)∧
    delimPhaseRel3117 A P p s h row r0 (A.add start i) (clauseMode3077 sat))

def delimOwnerRel3117(p s h row F N x u v:A.α):Prop:=
  ∃start L i r0,
    ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)∧
    r0=parserTime3093 A P u v (A.add start i)∧
    delimModesRel3117 A P p s h row F N x start L i r0

include P in
theorem delimPhaseExact3117(p s h row F N x u v start L i r0:A.α)(m:Nat):
    feval E (Arithmetic.push r0 (Arithmetic.push i (Arithmetic.push L (Arithmetic.push start (literalOwnerEnv3109 A p s h row F N x u v)))))
      (delimPhaseD3117 m)↔delimPhaseRel3117 A P p s h row r0 (A.add start i) m:=by
  unfold delimPhaseD3117 delimPhaseRel3117
  rw [phaseAppExact3101 A P,nTermEval3101 A P,nTermEval3101 A P,nTermEval3101 A P]
  have h3:A.succ (A.succ (A.succ A.zero))=num M 3:=by
    rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
  change phaseGraph3101 A p s h row r0 (A.succ (A.mul (A.succ (A.succ (A.succ A.zero))) (A.add start i))) _ _ _ _↔_
  rw [h3]
  rfl

include P in
theorem delimOwnerExact3117(p s h row F N x u v:A.α):
    feval E (literalOwnerEnv3109 A p s h row F N x u v) delimOwnerD3117↔
      delimOwnerRel3117 A P p s h row F N x u v:=by
  unfold delimOwnerD3117 delimOwnerRel3117
  change (∃start L i r0,feval E (Arithmetic.push r0 (Arithmetic.push i (Arithmetic.push L (Arithmetic.push start (literalOwnerEnv3109 A p s h row F N x u v))))) (dand _ _))↔_
  apply exists_congr;intro start;apply exists_congr;intro L;apply exists_congr;intro i;apply exists_congr;intro r0
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,clauseAppExact3109 A P,chronoAppExact3101 A P,Arithmetic.dor_eval]
  apply and_congr Iff.rfl;apply and_congr Iff.rfl
  unfold delimModesRel3117
  rw [boolCasesExact3109 A P,boolCasesExact3109 A P]
  apply or_congr
  · apply exists_congr;intro first
    unfold openDelimD3117
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,windowAppExact3101 A P,guardBoolExact3109 A P,delimPhaseExact3117 A P]
    rfl
  · apply exists_congr;intro sat
    unfold closeDelimD3117
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,windowAppExact3101 A P,guardBoolExact3109 A P,prefixHitAppExact3101 A P,delimPhaseExact3117 A P]
    rfl

#print axioms delimPhaseExact3117
#print axioms delimOwnerExact3117
end ATG.PAResearch.L2781
