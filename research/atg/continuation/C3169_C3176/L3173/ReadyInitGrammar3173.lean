import ReadyGrammar3157
import InitialAgreement3165
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "rankW" => embedWord2973 A nativeRankMarked2981

def Init3173(W n T F:A.α):Prop:=
  Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0)

def initNum3173:TS
  | 0=>nTerm3101 66
  | 1=>nTerm3101 7
  | 2=>.var 1
  | 3=>.var 2
  | _=>.zero

def initD3173:DFormula:=trueChecker3157 (dynInitial .decision 0) initNum3173 stepStrMap3157
include P in
theorem initExact3173(origin n T W F:A.α):
    feval E (stepEnv3157 A origin n T codeW W F) initD3173↔Init3173 A P W n T F:=by
  unfold initD3173 Init3173
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (stepEnv3157 A origin n T codeW W F) initNum3173=stepEnvI M q b n T A.zero A.zero:=by
    funext i;rcases i with _|_|_|_|_|i
    all_goals first | rfl | exact nTermEval3101 A P _ 66 | exact nTermEval3101 A P _ 7
  have hs:Arithmetic.envT E (stepEnv3157 A origin n T codeW W F) stepStrMap3157=stringsI M codeW W F:=by
    funext i;rcases i with _|_|i<;>rfl
  rw [hn,hs]

def ReadyInit3173(x origin W n T F:A.α):Prop:=
  Ready3157 A P x origin W n T F∧ltP A A.zero origin∧Init3173 A P W n T F

def readyInitD3173:DFormula:=
  dand readyD3157 (dand (dlt .zero (.var 1)) (substF readyStepMap3157 initD3173))

include P in
theorem readyInitExact3173(x origin W n T F:A.α):
    feval E (readyEnv3157 A x origin W n T F codeW rankW) readyInitD3173↔ReadyInit3173 A P x origin W n T F:=by
  unfold readyInitD3173 ReadyInit3173
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have hs:Arithmetic.envT E (readyEnv3157 A x origin W n T F codeW rankW) readyStepMap3157=stepEnv3157 A origin n T codeW W F:=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  rw [hs]
  exact and_congr (readyExact3157 A P x origin W n T F) (and_congr Iff.rfl (initExact3173 A P origin n T W F))

#print axioms initExact3173
#print axioms readyInitExact3173
end ATG.PAResearch.L2781
