import RawCap3321
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.ActualDecisionSyntax
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
-- Free [e,F,s], bind q,b,n,t,Z; [Z,t,n,b,q,e,F,s].
def rawCallMap3321:TS
  | 0=>.succ .zero | 1=>.var 4 | 2=>.var 3 | 3=>.var 2
  | 4=>.var 1 | 5=>.var 5 | 6=>.var 0 | _=>.var 6
def rawCapD3321(v:Bool):DFormula:=
  .ex (.ex (.ex (.ex (.ex (dand (dle (.var 1) (.var 7))
    (substF rawCallMap3321 (terminalCheckD v)))))))
def rawCapEnv3321(e F s:A.α):A.Env:=Arithmetic.push e (Arithmetic.push F (fun _=>s))
include P in
theorem rawCapSyntaxExact3321(v:Bool)(e F s:A.α):
    feval A (rawCapEnv3321 A e F s) (rawCapD3321 v)↔RawTerminal3321 A P v e F s:=by
  unfold rawCapD3321 RawTerminal3321
  rw [←feval_expanded A C]
  change (∃q b n t Z,feval E (Arithmetic.push Z (Arithmetic.push t (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q (rawCapEnv3321 A e F s)))))) (dand _ _))↔_
  apply exists_congr;intro q
  apply exists_congr;intro b
  apply exists_congr;intro n
  apply exists_congr;intro t
  apply exists_congr;intro Z
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E (expanded_base A C),Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (Arithmetic.push Z (Arithmetic.push t (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q (rawCapEnv3321 A e F s)))))) rawCallMap3321=
        Arithmetic.push (oneA A) (recordEnv A q b n t e Z F):=by
    funext i;rcases i with _|_|_|_|_|_|_|i<;>rfl
  rw [hm]
  change (leP A t s ∧ Check A P (terminalCheckD v) (recordEnv A q b n t e Z F))↔_
  rw [terminalCheck_exact A P]
  apply and_congr Iff.rfl
  apply formula_local _ (firstRecord_scoped v)
  all_goals intro i hi <;> interval_cases i <;> rfl

#print axioms rawCapSyntaxExact3321
end ATG.PAResearch.L3321
