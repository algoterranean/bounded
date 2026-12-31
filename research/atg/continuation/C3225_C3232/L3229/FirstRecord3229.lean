import Body3229
import PaperITerminalFormula
namespace ATG.PAResearch.L3229
open ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


include P in
theorem flagExact3229(q b n T E W F:A.α)(v:Bool):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (flag v)↔
      (M).bit (stateAtI M q b n T T (if v then q else sc M q)) W:=by
  cases v <;> rfl

include P in
theorem liveFlagsExact3229(q b n T E W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) liveFlags↔
      ltP A A.zero T ∧∀i,ltP A i T→
        ¬(M).bit (stateAtI M q b n T i q) W∧¬(M).bit (stateAtI M q b n T i (sc M q)) W:=by
  change (ltI M A.zero T∧∀i,leP A i T→ltI M i T→
      ¬(M).bit (stateAtI M q b n T i q) W∧¬(M).bit (stateAtI M q b n T i (sc M q)) W)↔_
  apply and_congr (strictPA3085 A P A.zero T)
  constructor
  · intro h i hi
    exact h i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi)
  · intro h i _ hi
    exact h i ((strictPA3085 A P _ _).mp hi)
#print axioms flagExact3229
#print axioms liveFlagsExact3229

include P in
theorem firstRecordExact3229(q b n T E W F:A.α)(v:Bool):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (firstRecord v)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (validNativeTraceFormula .decision)∧
      (ltP A A.zero T∧∀i,ltP A i T→
        ¬(M).bit (stateAtI M q b n T i q) W∧¬(M).bit (stateAtI M q b n T i (sc M q)) W)∧
      (M).bit (stateAtI M q b n T T (if v then q else sc M q)) W:=by
  unfold firstRecord
  change (_∧Eval M _ _ liveFlags∧Eval M _ _ (flag v))↔_
  rw [ liveFlagsExact3229 A P,flagExact3229 A P]
#print axioms firstRecordExact3229
end ATG.PAResearch.L3229
