import CountDefs3439
import CopyCells3425
namespace ATG.PAResearch.ROOT3439
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem countZero3439(mx k F j p:A.α):
 CountV A P mx k F A.zero A.zero j p=RoundV A P mx k F j p:=by
 by_cases hj:j=A.zero
 · subst j
   by_cases hp:p=A.zero
   · simp [CountV,RoundV,widthCell,hp]
   · have hn:¬leP A p A.zero:=by
       intro h
       exact hp (le_antisymm A C _ _ h (zero_le A C _))
     simp [CountV,RoundV,widthCell,hp,hn]
 · have hn:¬(p≠A.zero∧leP A p A.zero):=by
     rintro ⟨hp,h⟩
     exact hp (le_antisymm A C _ _ h (zero_le A C _))
   simp [CountV,RoundV,hj,hn]

include P in
theorem consumedPrefix3439(r p:A.α):
 (p≠A.zero∧leP A p (A.succ r))↔(p≠A.zero∧leP A p r)∨p=A.succ r:=by
 constructor
 · rintro ⟨h0,hle⟩
   rcases (L2525.le_lt_or_eq A C p (A.succ r)).mp hle with hlt|he
   · exact Or.inl ⟨h0,(lt_succ_le A C _ _).mp hlt⟩
   · exact Or.inr he
 · rintro (⟨h0,hle⟩|rfl)
   · exact ⟨h0,le_trans A C _ _ _ hle (lt_le A _ _ (lt_self_succ A C _))⟩
   · exact ⟨fun h=>lt_irrefl A C _ (h ▸ succ_pos A C r),le_refl A C _⟩

include P in
theorem scratchGrow3439(c p:A.α):
 (p=A.succ c→widthCell A P (A.succ c) p=num M 1)∧
 (p≠A.succ c→widthCell A P (A.succ c) p=widthCell A P c p):=by
 constructor
 · rintro rfl
   have h0:A.succ c≠A.zero:=by intro h;exact lt_irrefl A C _ (h ▸ succ_pos A C c)
   simp [widthCell,h0,le_refl A C _]
 · intro hp
   have he:leP A p (A.succ c)↔leP A p c:=by
     constructor
     · intro h
       rcases (L2525.le_lt_or_eq A C p (A.succ c)).mp h with hlt|he
       · exact (lt_succ_le A C _ _).mp hlt
       · exact False.elim (hp he)
     · intro h
       exact le_trans A C _ _ _ h (lt_le A _ _ (lt_self_succ A C _))
   simp [widthCell,he]

include P in
theorem countConsume3439(mx k F c r p:A.α):
 (p=A.succ r→CountV A P mx k F c (A.succ r) (num M 1) p=A.zero)∧
 (p≠A.succ r→CountV A P mx k F c (A.succ r) (num M 1) p=CountV A P mx k F c r (num M 1) p):=by
 constructor
 · rintro rfl
   simp [CountV,nOneNe A P,consumedPrefix3439 A P]
 · intro hp
   simp [CountV,nOneNe A P,consumedPrefix3439 A P,hp]

include P in
theorem unconsumedWidth3439(mx k F c r p:A.α)
 (hp:ltP A r p)(hpm:leP A p mx):
 CountV A P mx k F c r (num M 1) p=num M 1:=by
 have h0:p≠A.zero:=by intro h;rw [h] at hp;exact not_lt_zero A C _ hp
 have hnr:¬leP A p r:=lt_not_le A C _ _ hp
 have hp':ltP A p (A.succ mx):=(lt_succ_le A C _ _).mpr hpm
 have hmark:¬p=A.add (queryBase3431 A mx) k:=by
   intro he
   exact lt_irrefl A C _ (lt_trans A C _ _ _ (he ▸ hp') (queryBeyond A P mx k))
 have hhit:¬copyHit3431 A P mx k F p:=by
   rintro ⟨i,_,he,_⟩
   exact lt_irrefl A C _ (lt_trans A C _ _ _ (he ▸ hp') (queryBeyond A P mx i))
 have hdel:p≠A.succ mx:=by intro he;exact lt_irrefl A C _ (he ▸ hp')
 simp [CountV,nOneNe A P,hnr,QV,hmark,hhit,markedV,scanV,widthCell,h0,hdel,hpm]

#print axioms countZero3439
#print axioms consumedPrefix3439
#print axioms scratchGrow3439
#print axioms countConsume3439
#print axioms unconsumedWidth3439
end ATG.PAResearch.ROOT3439
