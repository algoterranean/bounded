import CopyCells3425
namespace ATG.PAResearch.ROOT3431
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425
open scoped Classical
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem queryPayload3431(mx k F i sealed:A.α)(hi:ltP A i k):
    QV A P mx k sealed F (num M 1) (A.add (queryBase3431 A mx) i)=
      if (M).bit i F then num M 1 else A.zero:=by
  have hne:A.add (queryBase3431 A mx) i≠A.add (queryBase3431 A mx) k:=by
    intro h;have he:=add_cancel_left A C _ _ _ h;subst k;exact lt_irrefl A C _ hi
  have hhit:copyHit3431 A P mx k F (A.add (queryBase3431 A mx) i)↔(M).bit i F:=by
    constructor
    · rintro ⟨l,_,he,hb⟩
      have he':i=l:=add_cancel_left A C _ _ _ he
      subst l;exact hb
    · intro hb;exact ⟨i,hi,rfl,hb⟩
  have hblank:=blankBeyond A P mx _ (queryBeyond A P mx i)
  simp [QV,nOneNe A P,hne,hhit,hblank]

include P in
theorem queryLeftMarker3431(mx k F sealed:A.α):
    QV A P mx k sealed F (num M 1) (A.succ mx)=num M 2:=by
  have hmark:A.succ mx≠A.add (queryBase3431 A mx) k:=by
    intro he;exact lt_irrefl A C _ (he ▸ queryBeyond A P mx k)
  have hhit:¬copyHit3431 A P mx k F (A.succ mx):=by
    rintro ⟨i,_,he,_⟩
    exact lt_irrefl A C _ (he.symm ▸ queryBeyond A P mx i)
  simp [QV,nOneNe A P,hmark,hhit,markedV]
include P in
theorem queryRightMarker3431(mx k F:A.α):
    QV A P mx k (oneA A) F (num M 1) (A.add (queryBase3431 A mx) k)=num M 2:=by
  simp [QV,nOneNe A P]

-- Physical qback relative head h: zero is the width delimiter, positive
-- positions 1..k are precisely the copied raw bits, then the right marker.
include P in
theorem queryBackPayload3431(mx k F h:A.α)(hh:ltP A A.zero h)(hk:leP A h k):
    ∃i,h=A.succ i∧ltP A i k∧
      QV A P mx k (oneA A) F (num M 1) (A.add (A.succ mx) h)=
        if (M).bit i F then num M 1 else A.zero:=by
  obtain ⟨i,he⟩:=(zero_or_succ A C h).resolve_left (fun hz=>not_lt_zero A C _ (hz ▸ hh))
  have hi:ltP A i k:=(succ_le_lt A C _ _).mp (he ▸ hk)
  have hp:A.add (A.succ mx) h=A.add (queryBase3431 A mx) i:=by
    rw [he,queryBase3431,(C).addS,succ_add A C]
    simp only [succ_add A C]
  exact ⟨i,he,hi,hp ▸ queryPayload3431 A P mx k F i (oneA A) hi⟩
#print axioms queryPayload3431
#print axioms queryLeftMarker3431
#print axioms queryRightMarker3431
#print axioms queryBackPayload3431
end ATG.PAResearch.ROOT3431
