import ClearCells3455
import AppendTail3447
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.Z3435
open scoped Classical
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
local notation "C" => core_of_literal_PA A P
include P in
theorem countBeforePayload3455(mx k F c r p:A.α)(hp:ltP A p (queryBase3431 A mx)):
 CountV A P mx k F c r (num M 1) p=
 if p≠A.zero∧leP A p r then A.zero else markedV A P mx (num M 1) p:=by
 have hne:∀i,p≠A.add (queryBase3431 A mx) i:=by
   intro i he
   exact lt_not_le A C _ _ hp (he.symm ▸ add_ge_left A (queryBase3431 A mx) i)
 have hh:¬copyHit3431 A P mx k F p:=by rintro ⟨i,_,he,_⟩;exact hne i he
 simp [CountV,QV,nOneNe A P,hne k,hh]

include P in
theorem countAfterPayload3455(mx k F c r p:A.α)(hr:leP A r mx)
 (hp:ltP A (A.add (queryBase3431 A mx) k) p):
 CountV A P mx k F c r (num M 1) p=A.zero:=by
 have hfar:ltP A r p:=le_lt_trans A C _ _ _ hr
   (lt_trans A C _ _ _ (lt_self_succ A C mx) (lt_trans A C _ _ _ (queryBeyond A P mx k) hp))
 have hn:¬leP A p r:=lt_not_le A C _ _ hfar
 simp [CountV,nOneNe A P,hn,queryTailBlank3435 A P mx k F (oneA A) p hp]

-- Rebinding is exact cell equality for the same physical word. The two
-- supplied bit equalities are precisely the conjuncts of MarkedConcat.
include P in
theorem rebindAppend3455(mx k F c r a B U p:A.α)(hr:leP A r mx)
 (hOld:∀i,ltP A i k→((M).bit i U↔(M).bit i F))
 (hNew:∀i,ltP A i a→((M).bit (A.add k i) U↔(M).bit i B)):
 AppendV A P mx k F c r a B (oneA A) (num M 1) p=
 CountV A P mx (A.add k a) U c r (num M 1) p:=by
 by_cases hp:ltP A p (queryBase3431 A mx)
 · have hb:ltP A p (appendBase3447 A mx k):=lt_le_trans A C _ _ _ hp (add_ge_left A _ _)
   rw [appendBefore3447 A P _ _ _ _ _ _ _ _ _ _ hb,
       countBeforePayload3455 A P _ _ _ _ _ _ hp,countBeforePayload3455 A P _ _ _ _ _ _ hp]
 · obtain ⟨i,hi⟩:=not_lt_le A C _ _ hp
   rw [←hi]
   by_cases hik:ltP A i k
   · have htotal:ltP A i (A.add k a):=lt_le_trans A C _ _ _ hik (add_ge_left A _ _)
     rw [appendOriginal3447 A P _ _ _ _ _ _ _ _ _ hr hik,
         countRawPayload3439 A P _ _ _ _ _ _ hr htotal]
     simp [(hOld i hik)]
   · obtain ⟨j,hj⟩:=not_lt_le A C _ _ hik
     rw [←hj,←add_assoc A C]
     change AppendV A P mx k F c r a B (oneA A) (num M 1) (A.add (appendBase3447 A mx k) j)=_
     by_cases hja:ltP A j a
     · have htot:ltP A (A.add k j) (A.add k a):=add_lt_mono_left A C _ _ _ hja
       have he:A.add (appendBase3447 A mx k) j=A.add (queryBase3431 A mx) (A.add k j):=by
          unfold appendBase3447; rw [add_assoc A C]
       rw [appendPayload3447 A P _ _ _ _ _ _ _ _ _ hja,add_assoc A C,countRawPayload3439 A P _ _ _ _ _ _ hr htot]
       simp [hNew j hja]
     · rcases (L2525.le_lt_or_eq A C a j).mp (not_lt_le A C _ _ hja) with hlt|heq
       · have hEnd:ltP A (A.add (appendBase3447 A mx k) a) (A.add (appendBase3447 A mx k) j):=add_lt_mono_left A C _ _ _ hlt
         have hEnd':ltP A (A.add (queryBase3431 A mx) (A.add k a)) (A.add (appendBase3447 A mx k) j):=by
           unfold appendBase3447 at hEnd ⊢
           rw [←add_assoc A C]
           exact hEnd
         rw [appendTail3447 A P _ _ _ _ _ _ _ _ _ hr hEnd]
         have he:A.add (A.add (queryBase3431 A mx) k) j=A.add (appendBase3447 A mx k) j:=rfl
         rw [he,countAfterPayload3455 A P _ _ _ _ _ _ hr hEnd']
       · subst j
         rw [appendRightMarker3447 A P]
         have he:A.add (A.add (queryBase3431 A mx) k) a=A.add (queryBase3431 A mx) (A.add k a):=add_assoc A C _ _ _
         rw [he]
         exact (countRightDelimiter3439 A P _ _ _ _ _ hr).symm
#print axioms countBeforePayload3455
#print axioms countAfterPayload3455
#print axioms rebindAppend3455
end ATG.PAResearch.ROOT3455
