import TerminalFlags3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem firstRecordExact3173(n T W F:A.α)(v:Bool):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (firstRecord v)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (validNativeTraceFormula .decision)∧
      (ltP A A.zero T∧∀i,ltP A i T→
        ¬(M).bit (stateAtI M q b n T i q) W∧¬(M).bit (stateAtI M q b n T i (sc M q)) W)∧
      (M).bit (stateAtI M q b n T T (if v then q else sc M q)) W:=by
  unfold firstRecord
  change (_∧Eval M _ _ liveFlags∧Eval M _ _ (flag v))↔_
  rw [liveFlagsExact3173 A P,flagExact3173 A P]
include P in
theorem terminalEarlierObstruction3173(n T Z W F:A.α)(v:Bool)(h:ltP A Z T)
    (hb:(M).bit (stateAtI M q b n T Z q) W∨(M).bit (stateAtI M q b n T Z (sc M q)) W):
    ¬Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (firstRecord v):=by
  intro hf
  have hno:=((firstRecordExact3173 A P n T W F v).mp hf).2.1.2 Z h
  exact hb.elim hno.1 hno.2
#print axioms firstRecordExact3173
#print axioms terminalEarlierObstruction3173
end ATG.PAResearch.L2781
