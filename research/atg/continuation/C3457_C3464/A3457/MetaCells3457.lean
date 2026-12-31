import CountBridge3439
import CountSyntax3439
import FirstCall3449
namespace ATG.PAResearch.A3457
open ATG.PAResearch.A3449
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C















include P in
theorem metadataOrigin(mx k U c r:A.α):CountV A P mx k U c r (num M 1) A.zero=num M 2:=by
 have hr:=metaRead A P mx k U A.zero (zero_le A C _)
 simp [CountV,nOneNe A P,hr,widthCell]

include P in
theorem metadataData(mx k U c r p:A.α)(hp:ltP A A.zero p)(hm:leP A p mx):
 CountV A P mx k U c r (num M 1) p=A.zero∨CountV A P mx k U c r (num M 1) p=num M 1:=by
 by_cases hc:leP A p r
 · exact Or.inl (consumedWidth3439 A P mx k U c r p (fun he=>lt_irrefl A C _ (he ▸ hp)) hc)
 · exact Or.inr (unconsumedWidth3439 A P mx k U c r p (by by_contra hn;exact hc (not_lt_le A C _ _ hn)) hm)

include P in
theorem countScratchBlank(j:A.α):CountV A P A.zero A.zero A.zero j A.zero A.zero (A.succ j)=A.zero:=by
 simp [CountV,widthCellBlank A P]
include P in
theorem countTableZero:StillTable 15 0 0 15 1 0 2 2:=by unfold StillTable;decide
include P in
theorem countTableOne:StillTable 15 0 1 16 1 0 2 2:=by unfold StillTable;decide
include P in
theorem countTableEnd:StillTable 15 0 2 68 0 2 1 1:=by unfold StillTable;decide

#print axioms metadataOrigin
#print axioms metadataData
#print axioms countScratchBlank
#print axioms countTableZero
#print axioms countTableOne
#print axioms countTableEnd
end ATG.PAResearch.A3457
