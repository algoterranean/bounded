import PrefixInduct3253
import Unclocked2933
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Actual internal exponent and fully populated literal physical history at
-- that bound. This permits a terminal-frozen suffix OR a timeout.
include P in
theorem variableBoundTrace3253(q b n e R F d:A.α)
    (h:Static3229 A P q b e R)(hF:(M).length F=A.succ n):
    ∃T W,PowGraph A P (A.add n (twoA A)) d T∧leP A (A.succ d) T∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .decision):=by
  obtain ⟨T,hT,_⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
  obtain ⟨W,hW⟩:=actualTraceTotal3253 A P q b n T e R F h hF
  exact ⟨T,W,hT,powerGraphLower2933 A P _ _ _ (add_ge_right A C _ _) hT,hW⟩
#print axioms variableBoundTrace3253
end ATG.PAResearch.L3253
