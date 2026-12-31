import ClearDefs3455
import CountBridge3439
import AppendPreserve3447
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
local notation "C" => core_of_literal_PA A P
include P in
theorem appendScratchIndependent3455(mx k F c c' r a B sealed j p:A.α)(hj:j≠A.zero):
 AppendV A P mx k F c r a B sealed j p=AppendV A P mx k F c' r a B sealed j p:=by
 simp [AppendV,CountV,hj]
include P in
theorem wipeScratch3455(mx k F c r a B sealed p:A.α):
 (p=A.succ c→AppendV A P mx k F c r a B sealed A.zero p=A.zero)∧
 (p≠A.succ c→AppendV A P mx k F c r a B sealed A.zero p=
       AppendV A P mx k F (A.succ c) r a B sealed A.zero p):=by
 constructor
 · rintro rfl;simp [AppendV,widthCellBlank A P]
 · intro hp
   simp only [AppendV,if_pos rfl]
   exact ((scratchGrow3439 A P c p).2 hp).symm
include P in
theorem clearOrigin3455(mx k F r a B p:A.α):
 (p=A.zero→ClearV A P mx k F r a B A.zero p=A.zero)∧
 (p≠A.zero→ClearV A P mx k F r a B A.zero p=AppendV A P mx k F A.zero r a B (oneA A) A.zero p):=by
 constructor
 · intro _;simp [ClearV]
 · intro hp
   have hn:¬leP A p A.zero:=by intro h;exact hp (le_antisymm A C _ _ h (zero_le A C _))
   simp [ClearV,AppendV,widthCell,hp,hn]
include P in
theorem clearQuery3455(mx k F r a B j p:A.α)(hj:j≠A.zero):
 ClearV A P mx k F r a B j p=AppendV A P mx k F A.zero r a B (oneA A) j p:=by
 simp [ClearV,hj]
include P in
theorem clearQueryData3455(mx k F r a B i:A.α)(hi:ltP A i k)(hr:leP A r mx):
 ClearV A P mx k F r a B (num M 1) (A.add (queryBase3431 A mx) i)=
 if (M).bit i F then num M 1 else A.zero:=by
 rw [clearQuery3455 A P _ _ _ _ _ _ _ _ (nOneNe A P)]
 exact appendOriginal3447 A P _ _ _ _ _ _ _ _ _ hr hi
include P in
theorem clearAppendedData3455(mx k F r a B i:A.α)(hi:ltP A i a):
 ClearV A P mx k F r a B (num M 1) (A.add (appendBase3447 A mx k) i)=
 if (M).bit i B then num M 1 else A.zero:=by
 rw [clearQuery3455 A P _ _ _ _ _ _ _ _ (nOneNe A P)]
 exact appendPayload3447 A P _ _ _ _ _ _ _ _ _ hi
include P in
theorem clearQueryMarker3455(mx k F r a B:A.α)(hr:leP A r mx):
 ClearV A P mx k F r a B (num M 1) (A.succ mx)=num M 2:=by
 rw [clearQuery3455 A P _ _ _ _ _ _ _ _ (nOneNe A P)]
 exact appendLeftMarker3447 A P _ _ _ _ _ _ _ _ hr
#print axioms appendScratchIndependent3455
#print axioms wipeScratch3455
#print axioms clearOrigin3455
#print axioms clearQuery3455
#print axioms clearQueryData3455
#print axioms clearAppendedData3455
#print axioms clearQueryMarker3455
end ATG.PAResearch.ROOT3455
