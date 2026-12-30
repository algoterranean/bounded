import OwnerApps3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

def guardBool3109(v:Bool)(f:DFormula):DFormula:=if v then f else .neg f
include P in
theorem guardBoolExact3109(ρ:A.Env)(v:Bool)(f:DFormula):
    feval E ρ (guardBool3109 v f)↔(v=true↔feval E ρ f):=by
  cases v <;> simp [guardBool3109,Arithmetic.feval]

def boolCases3109(f:Bool→DFormula):DFormula:=dor (f false) (f true)
include P in
theorem boolCasesExact3109(ρ:A.Env)(f:Bool→DFormula):
    feval E ρ (boolCases3109 f)↔∃v:Bool,feval E ρ (f v):=by
  unfold boolCases3109
  rw [Arithmetic.dor_eval]
  exact ⟨fun h=>h.elim (fun hf=>⟨false,hf⟩) (fun ht=>⟨true,ht⟩),fun ⟨v,h⟩=>by cases v;exact Or.inl h;exact Or.inr h⟩

-- After the six owner binders:
-- [r0,pol,a,i,L,start,p,s,h,row,F,N,x,u,v].
-- Every mode is selected by exact prefix-hit, sign polarity and Val
-- bit, not a free proposed finite-state trajectory.
def literalModesD3109(sat pos val:Bool):DFormula:=
  dand (guardBool3109 sat (prefixHitApp3101 (.var 3) (.var 12) (.var 5) (.var 4) (.var 11) (.var 10)))
    (dand (eqNum3101 (.var 1) (if pos then 1 else 0))
      (dand (guardBool3109 val (bitD (.var 12) (.var 2)))
        (literalPhaseApp3109 (.var 6) (.var 7) (.var 8) (.var 9) (.var 0)
          (.mul (nTerm3101 3) (.add (.var 5) (.var 3))) (.var 2)
          (nTerm3101 (base (clauseMode3077 sat))) (nTerm3101 (base (literalMode3077 sat pos)))
          (nTerm3101 (rewindMode3077 (sat || (val==pos)))))))
def literalOwnerD3109:DFormula:=
  .ex (.ex (.ex (.ex (.ex (.ex
    (dand (clauseApp3109 (.var 5) (.var 4) (.var 11) (.var 10))
      (dand (literalApp3101 (.var 1) (.var 2) (.var 3) (.var 5) (.var 4) (.var 11) (.var 10))
        (dand (chronoApp3101 (.var 0) (.add (.var 5) (.var 3)) (.var 13) (.var 14))
          (boolCases3109 (fun sat=>boolCases3109 (fun pos=>boolCases3109 (literalModesD3109 sat pos))))))))))))
def literalOwnerEnv3109(p s h row F N x u v:A.α):A.Env:=
  Arithmetic.push p (Arithmetic.push s (Arithmetic.push h (Arithmetic.push row
    (Arithmetic.push F (Arithmetic.push N (Arithmetic.push x (Arithmetic.push u (fun _=>v))))))))
def literalOwnerRel3109(p s h row F N x u v:A.α):Prop:=
  ∃start L i a pol r0,
    ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)∧
    RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol∧
    r0=parserTime3093 A P u v (A.add start i)∧
    ∃sat pos val:Bool,
      (sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)∧
      pol=(if pos then oneA A else A.zero)∧
      (val=true↔(M).bit a x)∧
      literalPhaseRel3101 A P p s h row r0 (A.mul (num M 3) (A.add start i)) a
        (num M (base (clauseMode3077 sat))) (num M (base (literalMode3077 sat pos))) (num M (rewindMode3077 (sat || (val==pos))))

include P in
theorem literalOwnerExact3109(p s h row F N x u v:A.α):
    feval E (literalOwnerEnv3109 A p s h row F N x u v) literalOwnerD3109↔
      literalOwnerRel3109 A P p s h row F N x u v:=by
  unfold literalOwnerD3109 literalOwnerRel3109
  change (∃start L i a pol r0,feval E (Arithmetic.push r0 (Arithmetic.push pol (Arithmetic.push a
    (Arithmetic.push i (Arithmetic.push L (Arithmetic.push start (literalOwnerEnv3109 A p s h row F N x u v)))))))
    (dand _ _))↔_
  apply exists_congr;intro start;apply exists_congr;intro L;apply exists_congr;intro i
  apply exists_congr;intro a;apply exists_congr;intro pol;apply exists_congr;intro r0
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,clauseAppExact3109 A P,
    literalAppExact3101 A P,chronoAppExact3101 A P,boolCasesExact3109 A P]
  apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  apply exists_congr;intro sat
  rw [boolCasesExact3109 A P];apply exists_congr;intro pos
  rw [boolCasesExact3109 A P];apply exists_congr;intro val
  unfold literalModesD3109
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,guardBoolExact3109 A P,prefixHitAppExact3101 A P,
    eqNumEval3101 A P,guardBoolExact3109 A P,bitD_internal E H Q,literalPhaseAppExact3109 A P,
    nTermEval3101 A P,nTermEval3101 A P,nTermEval3101 A P]
  have hp:num M (if pos then 1 else 0)=(if pos then oneA A else A.zero):=by
    cases pos
    · rfl
    · exact zero_add A C _
  have h3:A.succ (A.succ (A.succ A.zero))=num M 3:=by
    rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
    rfl
  rw [hp]
  apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  change literalPhaseRel3101 A P p s h row r0 (A.mul (A.succ (A.succ (A.succ A.zero))) (A.add start i)) a _ _ _↔_
  rw [h3]

#print axioms literalOwnerExact3109
end ATG.PAResearch.L2781
