import CountCells3439
import QueryRead3431
namespace ATG.PAResearch.ROOT3439
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem roundToCount3439(q b n T row s ip h mx k F W:A.α):
 RoundFrame A P q b n T row s ip h mx k F W↔
 CountFrame A P q b n T row s ip (num M 1) h mx k F A.zero A.zero A.zero W:=by
 unfold RoundFrame CountFrame
 have he:CountV A P mx k F A.zero A.zero=RoundV A P mx k F:=by funext j p;exact countZero3439 A P mx k F j p
 rw [he]
 rfl

include P in
theorem consumedWidth3439(mx k F c r p:A.α)(h0:p≠A.zero)(hp:leP A p r):
 CountV A P mx k F c r (num M 1) p=A.zero:=by
 simp [CountV,nOneNe A P,h0,hp]

include P in
theorem countDelimiter3439(mx k F c r:A.α)(hr:leP A r mx):
 CountV A P mx k F c r (num M 1) (A.succ mx)=num M 2:=by
 have hn:¬leP A (A.succ mx) r:=by
   intro h
   exact lt_not_le A C _ _ (lt_self_succ A C mx) (le_trans A C _ _ _ h hr)
 simp [CountV,nOneNe A P,hn,queryLeftMarker3431 A P]

include P in
theorem countRawPayload3439(mx k F c r i:A.α)(hr:leP A r mx)(hi:ltP A i k):
 CountV A P mx k F c r (num M 1) (A.add (queryBase3431 A mx) i)=
 if (M).bit i F then num M 1 else A.zero:=by
 have hp:ltP A r (A.add (queryBase3431 A mx) i):=
   le_lt_trans A C _ _ _ hr (lt_trans A C _ _ _ (lt_self_succ A C mx) (queryBeyond A P mx i))
 have hn:¬leP A (A.add (queryBase3431 A mx) i) r:=lt_not_le A C _ _ hp
 simp [CountV,nOneNe A P,hn,queryPayload3431 A P mx k F i (oneA A) hi]

include P in
theorem countRightDelimiter3439(mx k F c r:A.α)(hr:leP A r mx):
 CountV A P mx k F c r (num M 1) (A.add (queryBase3431 A mx) k)=num M 2:=by
 have hp:ltP A r (A.add (queryBase3431 A mx) k):=
   le_lt_trans A C _ _ _ hr (lt_trans A C _ _ _ (lt_self_succ A C mx) (queryBeyond A P mx k))
 have hn:¬leP A (A.add (queryBase3431 A mx) k) r:=lt_not_le A C _ _ hp
 simp [CountV,nOneNe A P,hn,queryRightMarker3431 A P]
#print axioms roundToCount3439
#print axioms consumedWidth3439
#print axioms countDelimiter3439
#print axioms countRawPayload3439
#print axioms countRightDelimiter3439
end ATG.PAResearch.ROOT3439
