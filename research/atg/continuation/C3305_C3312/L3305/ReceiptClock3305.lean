import ReplayCert3305
namespace ATG.PAResearch.L3305
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula PaperI.ActualDecisionSyntax
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem receiptLengthClock3305(v:Bool)(F n t Z d T:A.α)
    (h:ReservedReceipt3305 A P v F n t Z)(hp:PowGraph A P (A.add n (twoA A)) d T)
    (hl:leP A ((M).length Z) T):NumericTerminal A P v codeW F d:=by
  rw [numeric_terminal_exact A P,actual_terminal_iff_power A P]
  refine ⟨t,q,b,n,Z,?_,T,hp,le_trans A C _ _ _ (receiptElapsedPaid3305 A P v F n t Z h) hl⟩
  apply (formula_local _ (firstRecord_scoped v) _ _).mpr h
  all_goals intro j hj <;> interval_cases j <;> rfl
#print axioms receiptLengthClock3305
end ATG.PAResearch.L3305
