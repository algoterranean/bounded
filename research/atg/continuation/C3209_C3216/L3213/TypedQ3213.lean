import Signed3213
import PrefixGrammar3157
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3205
open ATG.TwoSorted PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open Arithmetic (feval push)
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "B" => expanded_beta A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C

-- The actual marked unary requirement, no external standard length.
def unaryD3213:DFormula:=dand (lenD (.var 0) (.succ (.var 1)))
  (dand (.all (.imp (dlt (.var 0) (.var 2)) (bitD (.var 1) (.var 0))))
    (bitD (.var 0) (.var 1)))
include P in
theorem unaryExact3213(u d:A.α):
    feval E (Arithmetic.push u (fun _=>d)) unaryD3213↔MarkedUnary2941 A P d u:=by
  unfold unaryD3213 MarkedUnary2941
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,lenD_graph E H Q (actualWordGraphs E H B I Q L),bitD_internal E H Q]
  apply and_congr Eq.comm
  apply and_congr _ Iff.rfl
  change (∀j,feval E (Arithmetic.push j (Arithmetic.push u (fun _=>d))) (dlt _ _)→
    feval E (Arithmetic.push j (Arithmetic.push u (fun _=>d))) (bitD _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,bitD_internal E H Q]
  rfl

-- Free state [assignment,timeUnary,clock,trace,n,b,q,t,challenge,u,d,F,e].
def fieldsEnv3213(t q b n trace clock timeUnary assn w u d F e:A.α):A.Env
  | 0=>assn | 1=>timeUnary | 2=>clock | 3=>trace | 4=>n | 5=>b | 6=>q | 7=>t
  | 8=>w | 9=>u | 10=>d | 11=>F | _=>e
def timeUnaryMap3213:TS:=fun i=>if i=0 then .var 1 else .var 7
def termN3213:TS
  | 0=>.var 6 | 1=>.var 5 | 2=>.var 4 | _=>.var 7
def termS3213:TS
  | 0=>.var 12 | 1=>.var 3 | _=>.var 11
def clockN3213:TS
  | 0=>.add (.var 4) twoT | 1=>.var 7 | _=>.var 10
def rawS3213(v:Bool):TS:=fun i=>if i=0 then .var 11 else if v then .var 0 else .var 8
def physicalFieldsD3213(v:Bool):DFormula:=
  dand (dle (.succ .zero) (.var 7))
   (dand (substF timeUnaryMap3213 unaryD3213)
    (dand (trueChecker3157 (PaperI.TerminalFormula.firstRecord v) termN3213 termS3213)
     (dand (trueChecker3157 PaperI.NativeFormula.clockFormula clockN3213 (fun _=>.var 2))
      (if v then trueChecker3157 ordinaryRawVerifierFormula (fun _=>.zero) (rawS3213 true)
       else dand (.eq (.var 0) (.succ .zero))
         (.neg (trueChecker3157 ordinaryRawVerifierFormula (fun _=>.zero) (rawS3213 false)))))))
def Fields3213(v:Bool)(t q b n trace clock timeUnary assn w d F e:A.α):Prop:=
    leP A (oneA A) t∧MarkedUnary2941 A P t timeUnary∧
    Eval M (terminalNums M q b n t) (terminalStrings M e F trace)
        (PaperI.TerminalFormula.firstRecord v)∧
    Eval M (clockNums M n t d) (fun _=>clock) PaperI.NativeFormula.clockFormula∧
    (if v then Check A P rawCheckD (rawEnv A F assn)
       else assn=oneA A∧¬Check A P rawCheckD (rawEnv A F w))
include P in
theorem fieldsExact3213(v:Bool)(t q b n trace clock timeUnary assn w u d F e:A.α):
    feval E (fieldsEnv3213 A t q b n trace clock timeUnary assn w u d F e) (physicalFieldsD3213 v)↔
      Fields3213 A P v t q b n trace clock timeUnary assn w d F e:=by
  unfold physicalFieldsD3213 Fields3213
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dle_eval E H,Arithmetic.substF_eval,trueCheckerExact3157 A P,
      trueCheckerExact3157 A P]
  have hu:Arithmetic.envT E (fieldsEnv3213 A t q b n trace clock timeUnary assn w u d F e) timeUnaryMap3213=
      Arithmetic.push timeUnary (fun _=>t):=by funext i;cases i<;>rfl
  rw [hu]
  have hn:Arithmetic.envT E (fieldsEnv3213 A t q b n trace clock timeUnary assn w u d F e) termN3213=
      terminalNums M q b n t:=by funext i;rcases i with _|_|_|i<;>rfl
  have hs:Arithmetic.envT E (fieldsEnv3213 A t q b n trace clock timeUnary assn w u d F e) termS3213=
      terminalStrings M e F trace:=by funext i;rcases i with _|_|i<;>rfl
  have hc:Arithmetic.envT E (fieldsEnv3213 A t q b n trace clock timeUnary assn w u d F e) clockN3213=
      clockNums M n t d:=by
    funext i
    rcases i with _|_|i
    · change A.add n (twoA A)=A.add n (ATGPaperIIIV0Arith.nv M 2)
      congr 1
      change twoA A=A.add (A.add A.zero (oneA A)) (oneA A)
      rw [zero_add A C,add_one A C]; rfl
    · rfl
    · rfl
  rw [hn,hs,hc]
  apply and_congr Iff.rfl
  apply and_congr (unaryExact3213 A P timeUnary t)
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  cases v
  · change feval E _ (dand _ (.neg _))↔(_∧_)
    rw [Arithmetic.dand_eval]
    apply and_congr Iff.rfl
    change (¬feval E _ (trueChecker3157 _ _ _))↔_
    rw [trueCheckerExact3157 A P,rawCheck_exact A P]
    rfl
  · rw [if_pos rfl,if_pos rfl,trueCheckerExact3157 A P,rawCheck_exact A P]
    rfl

#print axioms unaryExact3213
#print axioms fieldsExact3213
end ATG.PAResearch.L3213
