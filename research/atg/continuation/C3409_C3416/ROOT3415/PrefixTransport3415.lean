import PrefixGlue3415
import SearchInitKeep3411
import SearchStepKeep3411
namespace ATG.PAResearch.ROOT3415
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379
open ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3411
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem initTransport3415(q b n T e F:A.α):InitTransport3415 A P q b n T e F:=by
  intro target W V K hne h
  exact searchInitKeep3411 A P q b n T target W V e F K hne h
include P in
theorem stepTransport3415(q b n T e F:A.α):StepTransport3415 A P q b n T e F:=by
  intro target W V i K hi hn hn' h
  exact searchStepKeep3411 A P q b n T target W V e F i K hi hn hn' h
include P in
theorem prefixAdvanceWithLive3415(q b n T i e W F:A.α)
    (h:SearchPrefix3399 A P q b n T i e W F)(hi:ltP A i T)
    (live:LiveProvider3415 A P q b n T e F):
    ∃V,SearchPrefix3399 A P q b n T (A.succ i) e V F:=
  prefixFromPatch3415 A P q b n T i e W F h hi
    (patchByState3415 A P q b n T i e W F h hi live)
    (initTransport3415 A P q b n T e F) (stepTransport3415 A P q b n T e F)
#print axioms initTransport3415
#print axioms stepTransport3415
#print axioms prefixAdvanceWithLive3415
end ATG.PAResearch.ROOT3415
