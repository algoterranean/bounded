import OutputPrefixInduct3463
import ReadPayload3428
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.D3428
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem readbackPrefix3463(q b n T start row W out old l now:A.α)
 (hPrefix:OutputPrefix3463 A P q b n T row start out W)
 (hShape:sOutputShape M q b n T row W)
 (R:SearchReadback3428 A P q b n T start W out old)
 (S:SearchReadback3428 A P q b n T row W l now):
 leP A out l∧∀j,ltP A j out→((M).bit j old↔(M).bit j now):=by
 obtain ⟨l',hl'o,hl'T,hl'bit,hp⟩:=hPrefix
 have he:=outputLength_unique A P q b n T row W l' l hShape hl'T S.bounded hl'bit S.hot
 subst l'
 exact ⟨hl'o,fun j hj=>(R.bits j hj).trans ((hp j hj).trans (S.bits j (lt_le_trans A C _ _ _ hj hl'o)).symm)⟩

include P in
theorem readbackSilent3463(q b n T start row W out old now:A.α)
 (hPrefix:OutputPrefix3463 A P q b n T row start out W)
 (hShape:sOutputShape M q b n T row W)
 (R:SearchReadback3428 A P q b n T start W out old)
 (S:SearchReadback3428 A P q b n T row W out now):old=now:=by
 exact markedReadbackUnique3428 A P out old now R.len S.len (readbackPrefix3463 A P _ _ _ _ _ _ _ _ _ _ _ hPrefix hShape R S).2
#print axioms readbackPrefix3463
#print axioms readbackSilent3463
end ATG.PAResearch.ROOT3463
