import FullExpansion3531
import TokenPair3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
-- Genuine code tape readback of the complete represented expanded p,
-- as delivered by actualPreparedStart3571.
def PhysicalExpandedBits3587(V:A.α→A.α→A.α)(L p:A.α):Prop:=
 ∀j idx,ltP A j L→A.add j (A.succ idx)=L→V (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero)

include P in
theorem actualExpandedCell3587(V:A.α→A.α→A.α)(q b e da dc oa oc count p r j:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc count)→((M).bit idx p↔WholeBit3531 A P (beta E oa oc count) count q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc count) p)
 (hr:ltP A r count)(hj:ltP A j (rowLen3523 A P q (beta E da dc r))):
 V (num M 3) (A.succ (A.add (beta E oa oc r) j))=
  (if RowBit3523 A P j (beta E da dc r) q b e r (unaryDest3531 A q (beta E da dc r)) then num M 1 else A.zero):=by
 obtain ⟨idx,hidx,he⟩:=expandedRowAddress3531 A P count da dc q oa oc r j ho hr hj
 have hj':ltP A (A.add (beta E oa oc r) j) (beta E oa oc count):=⟨idx,he⟩
 have hbit:= (hb idx hidx).trans (wholeRowBit3531 A P count q b e da dc oa oc r j idx ho hr hj he)
 rw [hCode _ idx hj' he]
 by_cases h:(M).bit idx p
 · simp [h,hbit.mp h]
 · have h':¬RowBit3523 A P j (beta E da dc r) q b e r (unaryDest3531 A q (beta E da dc r)):=fun hh=>h (hbit.mpr hh)
   simp [h,h']
#print axioms actualExpandedCell3587
end ATG.PAResearch.Z3587
