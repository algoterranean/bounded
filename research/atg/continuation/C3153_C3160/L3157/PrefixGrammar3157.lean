import AdvancePrefix3149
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

-- Literal compilation of any of the original native checker formulas.
-- Insert the actual Boolean output 1, not an assumed proof or oracle.
def checkTrueMap3157:TS
  | 0=>.succ .zero
  | i+1=>.var i
def trueChecker3157(p:Formula)(n s:TS):DFormula:=substF checkTrueMap3157 (checkerGraph p n s)
include P in
theorem trueCheckerExact3157(ρ:A.Env)(p:Formula)(n s:TS):
    feval E ρ (trueChecker3157 p n s)↔Eval M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) p:=by
  unfold trueChecker3157
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ checkTrueMap3157=Arithmetic.push (oneA A) ρ:=by
    funext i;cases i <;> rfl
  rw [he]
  refine (checker_graph_eval A P p n s ρ (oneA A)).trans ?_
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

-- Free [row,n,T,code,W,F]. The code is a represented parameter,
-- avoiding a gigantic numeral or hidden external code computation.
def stepNumMap3157:TS
  | 0=>nTerm3101 66
  | 1=>nTerm3101 7
  | 2=>.var 1
  | 3=>.var 2
  | 4=>.var 0
  | _=>.zero
def stepStrMap3157:TS
  | 0=>.var 3
  | 1=>.var 4
  | _=>.var 5
def stepD3157:DFormula:=trueChecker3157 (dynStep .decision (free 4) 0) stepNumMap3157 stepStrMap3157
def stepEnv3157(row n T code W F:A.α):A.Env:=
  Arithmetic.push row (Arithmetic.push n (Arithmetic.push T (Arithmetic.push code (Arithmetic.push W (fun _=>F)))))
include P in
theorem stepExact3157(row n T code W F:A.α):
    feval E (stepEnv3157 A row n T code W F) stepD3157↔
      Eval M (stepEnvI M q b n T row A.zero) (stringsI M code W F) (dynStep .decision (free 4) 0):=by
  unfold stepD3157
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (stepEnv3157 A row n T code W F) stepNumMap3157=stepEnvI M q b n T row A.zero:=by
    funext i
    rcases i with _|_|_|_|_|i
    · exact nTermEval3101 A P _ 66
    · exact nTermEval3101 A P _ 7
    all_goals rfl
  have hs:Arithmetic.envT E (stepEnv3157 A row n T code W F) stepStrMap3157=stringsI M code W F:=by
    funext i;rcases i with _|_|i <;> rfl
  rw [hn,hs]

-- Free [endp,n,T,code,W,F]. Literal arithmetic induction can now
-- quantify over EVERY actual native transition in a prefix.
def prefixStepMap3157:TS
  | 0=>.var 0
  | j+1=>.var (j+2)
def prefixStepsD3157:DFormula:=.all (.imp (dlt (.var 0) (.var 1)) (substF prefixStepMap3157 stepD3157))
include P in
theorem prefixStepsExact3157(endp n T code W F:A.α):
    feval E (stepEnv3157 A endp n T code W F) prefixStepsD3157↔
    ∀i,ltP A i endp→Eval M (stepEnvI M q b n T i A.zero) (stringsI M code W F) (dynStep .decision (free 4) 0):=by
  unfold prefixStepsD3157
  change (∀i,feval E (Arithmetic.push i (stepEnv3157 A endp n T code W F)) (dlt _ _)→
    feval E (Arithmetic.push i (stepEnv3157 A endp n T code W F)) (substF prefixStepMap3157 stepD3157))↔_
  apply forall_congr';intro i
  rw [Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push i (stepEnv3157 A endp n T code W F)) prefixStepMap3157=
      stepEnv3157 A i n T code W F:=by
    funext k;cases k <;> rfl
  rw [he,stepExact3157 A P]
  rfl

#print axioms trueCheckerExact3157
#print axioms stepExact3157
#print axioms prefixStepsExact3157
end ATG.PAResearch.L2781
