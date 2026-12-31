import PrefixTransport3415
import SearchLive3412
import CompilerTrace3415
namespace ATG.PAResearch.ROOT3415
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3411 ATG.PAResearch.D3412
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3369 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem liveProvider3415(q b n T e F:A.α):LiveProvider3415 A P q b n T e F:=by
  intro i W s h hi hl hb
  exact searchLive3412 A P q b n T i e W F s h hi hl hb
-- Both old and new row facts are now actual derived theorems.
include P in
theorem searchPrefixAdvance3415(q b n T i e W F:A.α)
    (h:SearchPrefix3399 A P q b n T i e W F)(hi:ltP A i T):
    ∃V,SearchPrefix3399 A P q b n T (A.succ i) e V F:=
  prefixAdvanceWithLive3415 A P q b n T i e W F h hi (liveProvider3415 A P q b n T e F)
-- For any legal internally represented search code and any internal
-- marked input and horizon, PA supplies the original full physical trace.
-- This does not assert termination, polynomial timing, or a valid witness.
include P in
theorem fullSearchProvider3415:FullSearchProvider3415 A P:=by
  intro q b n T e R F hS hF hm
  exact actualSearchBody3415 A P q b n T e R F hS hF hm
    (liveProvider3415 A P q b n T e F)
    (initTransport3415 A P q b n T e F) (stepTransport3415 A P q b n T e F)
include P in
theorem actualSearchTraceTotal3415(q b n T e R F:A.α)
    (hStatic:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e R F) (staticFormula .search))
    (hF:(M).length F=sc M n)(hmF:(M).bit n F):
    ∃W,Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search):=
  fullSearchProvider3415 A P q b n T e R F hStatic hF hmF
include P in
theorem actualCompiledTrace3415(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' R' e',b'=(M).length (A.succ (wrapQ A P q))∧
     RankLocal3229 A P (wrapQ A P q) b' R'∧
     Eval M (fun i=>if i=0 then wrapQ A P q else b') (fun i=>if i=0 then e' else R') (staticFormula .search)∧
     RowBits A P ATG.PAResearch.A3369.wrappedRowsD (wrapParams A P q b e R) (wrapQ A P q) b' e'∧
     ∀n T F,(M).length F=sc M n→(M).bit n F→
       ∃W,Eval M (stepEnvI M (wrapQ A P q) b' n T A.zero A.zero) (stringsI M e' W F) (validNativeTraceFormula .search)∧
         (ltP A A.zero T→SFrame A P (wrapQ A P q) b' n T (sc M A.zero) (M).one (M).one W (initH A P) (initV A P)∧
           (M).bit (sOutLen M (wrapQ A P q) b' n T (sc M A.zero) A.zero) W):=
  compilerTraceEntry3415 A P q b e R hs (fullSearchProvider3415 A P)

#print axioms liveProvider3415
#print axioms searchPrefixAdvance3415
#print axioms fullSearchProvider3415
#print axioms actualSearchTraceTotal3415
#print axioms actualCompiledTrace3415
end ATG.PAResearch.ROOT3415
