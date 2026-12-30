import PreludeShape3181
import ShapeAgreement3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
include P in
theorem goodTransfer3181(n T endp R U V:A.α)
    (hend:leP A endp R)(hroom:leP A endp T)
    (hgood:GoodPrefix3181 A P n T endp U)
    (hagree:∀i,leP A i T→ltP A i R→RowAgree3149 A P n T i U V):
    GoodPrefix3181 A P n T endp V:=by
  intro i hi
  have h:=hagree i (lt_le A _ _ (lt_le_trans A C _ _ _ hi hroom)) (lt_le_trans A C _ _ _ hi hend)
  exact ⟨(shapeAgree3173 A P n T i U V h).mp (hgood i hi).1,(liveAgree3181 A P n T i U V h).mp (hgood i hi).2⟩
include P in
theorem goodAppend3181(n T start count W:A.α)
    (hpre:GoodPrefix3181 A P n T start W)
    (htail:∀k,ltP A k count→shapeI2997 M q b n T (A.add start k) W∧LiveRow3181 A P n T (A.add start k) W):
    GoodPrefix3181 A P n T (A.add start count) W:=by
  intro i hi
  by_cases h:ltP A i start
  · exact hpre i h
  · obtain ⟨k,hk⟩:=not_lt_le A C _ _ h
    have hlt:ltP A k count:=add_lt_cancel_left A C _ _ start (hk.symm ▸ hi)
    exact hk ▸ htail k hlt
#print axioms goodTransfer3181
#print axioms goodAppend3181
end ATG.PAResearch.L2781
