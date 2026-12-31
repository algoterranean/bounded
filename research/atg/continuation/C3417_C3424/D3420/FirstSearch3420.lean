import SearchFirst3412
import SearchTotal3415
import PaperITerminalFormula
namespace ATG.PAResearch.D3420
open ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3412
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


-- Literal .search version of the historical firstRecord formula.
-- The full trace body is the original historical native formula.
def searchFlag3420(v:Bool):Formula:=
  (bit (dynState .search dynT (if v then dynQ else succ dynQ)) 1) 0
def searchLiveFlags3420:Formula:=
  (PaperI.NativeFormula.and (lt zero dynT)
    (all dynT fun i=>imp (lt i dynT)
      (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit (dynState .search i dynQ) 1))
        (PaperI.NativeFormula.not (bit (dynState .search i (succ dynQ)) 1))))) 0
def firstSearchRecord3420(v:Bool):Formula:=
  .and (validNativeTraceFormula .search) (.and searchLiveFlags3420 (searchFlag3420 v))

include P in
theorem searchFlagExact3420(q b n T E W F:A.α)(v:Bool):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (searchFlag3420 v)↔
      (M).bit (sStateAt M q b n T T (if v then q else sc M q)) W:=by
  cases v <;> rfl

include P in
theorem searchLiveFlagsExact3420(q b n T E W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) searchLiveFlags3420↔
      ltP A A.zero T ∧∀i,ltP A i T→
        ¬(M).bit (sStateAt M q b n T i q) W∧¬(M).bit (sStateAt M q b n T i (sc M q)) W:=by
  change (ltI M A.zero T∧∀i,leP A i T→ltI M i T→
      ¬(M).bit (sStateAt M q b n T i q) W∧¬(M).bit (sStateAt M q b n T i (sc M q)) W)↔_
  apply and_congr (strictPA3085 A P A.zero T)
  constructor
  · intro h i hi
    exact h i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi)
  · intro h i _ hi
    exact h i ((strictPA3085 A P _ _).mp hi)
#print axioms searchFlagExact3420
#print axioms searchLiveFlagsExact3420

include P in
theorem firstSearchRecordExact3420(q b n T E W F:A.α)(v:Bool):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (firstSearchRecord3420 v)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (validNativeTraceFormula .search)∧
      (ltP A A.zero T∧∀i,ltP A i T→
        ¬(M).bit (sStateAt M q b n T i q) W∧¬(M).bit (sStateAt M q b n T i (sc M q)) W)∧
      (M).bit (sStateAt M q b n T T (if v then q else sc M q)) W:=by
  unfold firstSearchRecord3420
  change (_∧Eval M _ _ searchLiveFlags3420∧Eval M _ _ (searchFlag3420 v))↔_
  rw [ searchLiveFlagsExact3420 A P,searchFlagExact3420 A P]
#print axioms firstSearchRecordExact3420
include P in
theorem prefixFromSearchTrace3420(q b n T e W F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search)):
    SearchPrefix3399 A P q b n T T e W F:=by
  obtain ⟨hF,hF',hW,hW',hinit,hshape,hstep⟩:=(searchBody_exact A P q b n T e W F).mp h.2
  exact ⟨h.1,hF,hF',hW,hW',hinit,hshape,hstep⟩

#print axioms prefixFromSearchTrace3420
end ATG.PAResearch.D3420
