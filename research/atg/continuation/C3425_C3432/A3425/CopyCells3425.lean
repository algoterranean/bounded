import InputBack3425
import QDefs3431
namespace ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431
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
theorem oneA_num : oneA A=num M 1:= (zero_add A C _).symm

include P in
theorem zeroNotOne : A.zero≠oneA A:=by rw [oneA_num A P]; exact Ne.symm (nOneNe A P)

include P in
theorem queryBeyond(mx k:A.α):ltP A (A.succ mx) (A.add (queryBase3431 A mx) k):=
 lt_le_trans A C _ _ _ (lt_self_succ A C _) (add_ge_left A _ _)

include P in
theorem noHitHead(mx k F:A.α):¬copyHit3431 A P mx k F (A.add (queryBase3431 A mx) k):=by
 rintro ⟨j,hj,he,_⟩
 have hh:=add_cancel_left A C _ _ (queryBase3431 A mx) he
 exact lt_irrefl A C _ (hh ▸ hj)

include P in
theorem queryHeadBlank(mx k F:A.α):QV A P mx k A.zero F (num M 1) (A.add (queryBase3431 A mx) k)=A.zero:=by
 simp [QV,nOneNe A P,zeroNotOne A P,noHitHead A P,blankBeyond A P _ _ (queryBeyond A P mx k)]

include P in
theorem queryZero(mx F:A.α)(j p:A.α):QV A P mx A.zero A.zero F j p=markedV A P mx j p:=by
 by_cases he:j=A.zero
 · simp [QV,he,markedV,scanV]
 · have hhit:¬copyHit3431 A P mx A.zero F p:=by
     rintro ⟨i,hi,_,_⟩;exact lt_irrefl A C _ (le_lt_trans A C _ _ _ (zero_le A C _) hi)
   simp [QV,he,zeroNotOne A P,hhit]

include P in
theorem copyHitNext(mx k F p:A.α):copyHit3431 A P mx (A.succ k) F p↔
 copyHit3431 A P mx k F p∨(p=A.add (queryBase3431 A mx) k∧(M).bit k F):=by
 constructor
 · rintro ⟨i,hi,he,hb⟩
   rcases (L2525.le_lt_or_eq A C i k).mp ((lt_succ_le A C _ _).mp hi) with hh|rfl
   · exact Or.inl ⟨i,hh,he,hb⟩
   · exact Or.inr ⟨he,hb⟩
 · rintro (⟨i,hi,he,hb⟩|⟨he,hb⟩)
   · exact ⟨i,lt_trans A C _ _ _ hi (lt_self_succ A C _),he,hb⟩
   · exact ⟨k,lt_self_succ A C _,he,hb⟩

include P in
theorem copyUpdate(mx k F j p:A.α)(hj:j≠A.zero):
 (p=A.add (queryBase3431 A mx) k→QV A P mx (A.succ k) A.zero F j p=(if (M).bit k F then num M 1 else A.zero))∧
 (p≠A.add (queryBase3431 A mx) k→QV A P mx (A.succ k) A.zero F j p=QV A P mx k A.zero F j p):=by
 constructor
 · intro he;subst p
   have hb:markedV A P mx j (A.add (queryBase3431 A mx) k)=A.zero:=by
     have hp:=queryBeyond A P mx k
     have hn:A.add (queryBase3431 A mx) k≠A.succ mx:=by intro h;rw [h] at hp;exact lt_irrefl A C _ hp
     have hz:A.add (queryBase3431 A mx) k≠A.zero:=by intro h;rw [h] at hp;exact lt_irrefl A C _ (le_lt_trans A C _ _ _ (zero_le A C _) hp)
     have hl:¬leP A (A.add (queryBase3431 A mx) k) mx:=lt_not_le A C _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) hp)
     simp [markedV,scanV,widthCell,hj,hn,hz,hl]
   simp [QV,hj,zeroNotOne A P,copyHitNext A P,noHitHead A P,hb]
 · intro he
   simp [QV,hj,zeroNotOne A P,copyHitNext A P,he]

include P in
theorem sealUpdate(mx k F j p:A.α)(hj:j≠A.zero):
 (p=A.add (queryBase3431 A mx) k→QV A P mx k (oneA A) F j p=num M 2)∧
 (p≠A.add (queryBase3431 A mx) k→QV A P mx k (oneA A) F j p=QV A P mx k A.zero F j p):=by
 constructor
 · intro he;simp [QV,hj,he]
 · intro he;simp [QV,hj,he,zeroNotOne A P]

#print axioms queryBeyond
#print axioms queryHeadBlank
#print axioms queryZero
#print axioms copyUpdate
#print axioms sealUpdate
end ATG.PAResearch.A3425
