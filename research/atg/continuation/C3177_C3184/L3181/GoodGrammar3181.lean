import GoodJoin3181
import ReadyInitGrammar3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.NativeDynamic2957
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

def liveRowFormula3181:Formula:=
  (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit (dynState .decision (free 4) dynQ) 1))
    (PaperI.NativeFormula.not (bit (dynState .decision (free 4) (succ dynQ)) 1))) 0

def shapeD3181:DFormula:=trueChecker3157 (dynShape .decision (free 4) 0) stepNumMap3157 stepStrMap3157
def liveRowD3181:DFormula:=trueChecker3157 liveRowFormula3181 stepNumMap3157 stepStrMap3157
include P in
theorem shapeLiveExact3181(row n T W F:A.α):
    feval E (stepEnv3157 A row n T codeW W F) (dand shapeD3181 liveRowD3181)↔
      shapeI2997 M q b n T row W∧LiveRow3181 A P n T row W:=by
  rw [Arithmetic.dand_eval]
  unfold shapeD3181 liveRowD3181
  rw [trueCheckerExact3157 A P,trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (stepEnv3157 A row n T codeW W F) stepNumMap3157=stepEnvI M q b n T row A.zero:=by
    funext i;rcases i with _|_|_|_|_|i
    · exact nTermEval3101 A P _ 66
    · exact nTermEval3101 A P _ 7
    all_goals rfl
  have hs:Arithmetic.envT E (stepEnv3157 A row n T codeW W F) stepStrMap3157=stringsI M codeW W F:=by
    funext i;rcases i with _|_|i <;> rfl
  rw [hn,hs]
  exact and_congr (shapeExact2997 M q b n T row codeW W F (C).add0 (add_assoc A C)) Iff.rfl

def goodPrefixD3181:DFormula:=.all (.imp (dlt (.var 0) (.var 1)) (substF prefixStepMap3157 (dand shapeD3181 liveRowD3181)))
include P in
theorem goodPrefixExact3181(endp n T W F:A.α):
    feval E (stepEnv3157 A endp n T codeW W F) goodPrefixD3181↔GoodPrefix3181 A P n T endp W:=by
  unfold goodPrefixD3181 GoodPrefix3181
  change (∀i,feval E (Arithmetic.push i (stepEnv3157 A endp n T codeW W F)) (dlt _ _)→
    feval E (Arithmetic.push i (stepEnv3157 A endp n T codeW W F)) (substF _ _))↔_
  apply forall_congr';intro i
  rw [Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push i (stepEnv3157 A endp n T codeW W F)) prefixStepMap3157=
      stepEnv3157 A i n T codeW W F:=by
    funext k;cases k <;> rfl
  rw [he]
  exact imp_congr Iff.rfl (shapeLiveExact3181 A P i n T W F)

def ReadyGood3181(x origin W n T F:A.α):Prop:=
    ReadyInit3173 A P x origin W n T F∧leP A n origin∧GoodPrefix3181 A P n T origin W

def readyGoodD3181:DFormula:=
    dand readyInitD3173 (dand (dle (.var 3) (.var 1)) (substF readyStepMap3157 goodPrefixD3181))
include P in
theorem readyGoodExact3181(x origin W n T F:A.α):
    feval E (readyEnv3157 A x origin W n T F codeW rankW) readyGoodD3181↔ReadyGood3181 A P x origin W n T F:=by
  unfold readyGoodD3181 ReadyGood3181
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (readyEnv3157 A x origin W n T F codeW rankW) readyStepMap3157=
      stepEnv3157 A origin n T codeW W F:=by
    funext i;rcases i with _|_|_|_|_|i<;>rfl
  rw [he]
  exact and_congr (readyInitExact3173 A P x origin W n T F) (and_congr Iff.rfl (goodPrefixExact3181 A P origin n T W F))
#print axioms shapeLiveExact3181
#print axioms goodPrefixExact3181
#print axioms readyGoodExact3181
end ATG.PAResearch.L2781
