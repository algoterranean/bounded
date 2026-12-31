import LastSelected3499
import ReadScan3237
namespace ATG.PAResearch.Z3499
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem inputReadBound3499(n h a F:A.α)(hread:inputSymbolI M n h a F):
 leP A a (num M 3):=by
 rcases hread with ⟨_,rfl⟩|⟨_,rfl⟩|⟨j,_,_,_,ha|ha⟩
 · exact zero_le A C _
 · exact le_refl A C _
 · rw [ha.2,show (M).one=num M 1 from (zero_add A C _).symm]
   exact numMono2965 A P _ _ (by decide : 1≤3)
 · rw [ha.2];exact numMono2965 A P _ _ (by decide : 2≤3)

include P in
theorem workReadBound3499(q b n T i j a W:A.α)(hread:readI M q b n T i j a W):
 leP A a (num M 2):=by
 obtain ⟨h,_,_,ha⟩:=hread
 rcases ha with ⟨rfl,_,_⟩|⟨h1,_,_⟩|⟨rfl,_,_⟩
 · exact zero_le A C _
 · rw [h1,show (M).one=num M 1 from (zero_add A C _).symm]
   exact numMono2965 A P _ _ (by decide : 1≤2)
 · exact le_refl A C _

-- Physical table ordinal bound is not an extra resource premise.
include P in
theorem actualScanBound3499(q b n T i W F s h a w0 w1 w2 w3 w4:A.α)
 (hs:ltP A s q)(ha:inputSymbolI M n h a F)
 (h0:readI M q b n T i (num M 0) w0 W)
 (h1:readI M q b n T i (num M 1) w1 W)
 (h2:readI M q b n T i (num M 2) w2 W)
 (h3:readI M q b n T i (num M 3) w3 W)
 (h4:readI M q b n T i (num M 4) w4 W):
 ltP A (scanRowI M s a w0 w1 w2 w3 w4) (A.mul (num M 972) q):=by
 rw [mul_comm A C]
 exact scanBound3237 A P s q a w0 w1 w2 w3 w4 hs (inputReadBound3499 A P _ _ _ _ ha)
   (workReadBound3499 A P _ _ _ _ _ _ _ _ h0) (workReadBound3499 A P _ _ _ _ _ _ _ _ h1)
   (workReadBound3499 A P _ _ _ _ _ _ _ _ h2) (workReadBound3499 A P _ _ _ _ _ _ _ _ h3)
   (workReadBound3499 A P _ _ _ _ _ _ _ _ h4)

#print axioms inputReadBound3499
#print axioms workReadBound3499
#print axioms actualScanBound3499
end ATG.PAResearch.Z3499
