import AppendDefs3447
import CountBridge3439
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem appendRangeZero3447(mx k p:A.α):¬appendRange3447 A mx k A.zero p:=by
 rintro ⟨i,hi,_⟩
 exact not_lt_zero A C _ hi
include P in
theorem appendZero3447(mx k F c r B j p:A.α):
 AppendV A P mx k F c r A.zero B A.zero j p=CountV A P mx k F c r j p:=by
 have hn:¬appendHit3447 A P mx k A.zero B p:=by
   rintro ⟨i,hi,_,_⟩;exact not_lt_zero A C _ hi
 by_cases hj:j=A.zero <;> simp [AppendV,CountV,hj,zeroNotOne A P,hn,appendRangeZero3447 A P]
include P in
theorem appendRangeNext3447(mx k a p:A.α):
 appendRange3447 A mx k (A.succ a) p↔
 appendRange3447 A mx k a p∨p=A.add (appendBase3447 A mx k) a:=by
 constructor
 · rintro ⟨i,hi,he⟩
   rcases (L2525.le_lt_or_eq A C i a).mp ((lt_succ_le A C _ _).mp hi) with hh|rfl
   · exact Or.inl ⟨i,hh,he⟩
   · exact Or.inr he
 · rintro (⟨i,hi,he⟩|he)
   · exact ⟨i,lt_trans A C _ _ _ hi (lt_self_succ A C a),he⟩
   · exact ⟨a,lt_self_succ A C a,he⟩
include P in
theorem appendHitNext3447(mx k a B p:A.α):
 appendHit3447 A P mx k (A.succ a) B p↔
 appendHit3447 A P mx k a B p∨(p=A.add (appendBase3447 A mx k) a∧(M).bit a B):=by
 constructor
 · rintro ⟨i,hi,he,hb⟩
   rcases (L2525.le_lt_or_eq A C i a).mp ((lt_succ_le A C _ _).mp hi) with hh|rfl
   · exact Or.inl ⟨i,hh,he,hb⟩
   · exact Or.inr ⟨he,hb⟩
 · rintro (⟨i,hi,he,hb⟩|⟨he,hb⟩)
   · exact ⟨i,lt_trans A C _ _ _ hi (lt_self_succ A C a),he,hb⟩
   · exact ⟨a,lt_self_succ A C a,he,hb⟩
include P in
theorem appendNoRangeEnd3447(mx k a:A.α):
 ¬appendRange3447 A mx k a (A.add (appendBase3447 A mx k) a):=by
 rintro ⟨i,hi,he⟩
 have hh:=add_cancel_left A C _ _ (appendBase3447 A mx k) he
 exact lt_irrefl A C _ (hh ▸ hi)
include P in
theorem appendNoHitEnd3447(mx k a B:A.α):
 ¬appendHit3447 A P mx k a B (A.add (appendBase3447 A mx k) a):=by
 rintro ⟨i,hi,he,_⟩
 exact appendNoRangeEnd3447 A P mx k a ⟨i,hi,he⟩
include P in
theorem appendWrite3447(mx k F c r a B j p:A.α)(hj:j≠A.zero):
 (p=A.add (appendBase3447 A mx k) a→AppendV A P mx k F c r (A.succ a) B A.zero j p=
   if (M).bit a B then num M 1 else A.zero)∧
 (p≠A.add (appendBase3447 A mx k) a→AppendV A P mx k F c r (A.succ a) B A.zero j p=
   AppendV A P mx k F c r a B A.zero j p):=by
 constructor
 · rintro rfl
   simp [AppendV,hj,zeroNotOne A P,appendHitNext3447 A P,appendRangeNext3447 A P,appendNoHitEnd3447 A P,appendNoRangeEnd3447 A P]
 · intro hp
   simp [AppendV,hj,zeroNotOne A P,appendHitNext3447 A P,appendRangeNext3447 A P,hp]
include P in
theorem appendSeal3447(mx k F c r a B j p:A.α)(hj:j≠A.zero):
 (p=A.add (appendBase3447 A mx k) a→AppendV A P mx k F c r a B (oneA A) j p=num M 2)∧
 (p≠A.add (appendBase3447 A mx k) a→AppendV A P mx k F c r a B (oneA A) j p=
  AppendV A P mx k F c r a B A.zero j p):=by
 constructor
 · intro hp;simp [AppendV,hj,hp]
 · intro hp;simp [AppendV,hj,hp,zeroNotOne A P]

include P in
theorem appendPayload3447(mx k F c r a B sealed i:A.α)(hi:ltP A i a):
 AppendV A P mx k F c r a B sealed (num M 1) (A.add (appendBase3447 A mx k) i)=
 if (M).bit i B then num M 1 else A.zero:=by
 have hne:A.add (appendBase3447 A mx k) i≠A.add (appendBase3447 A mx k) a:=by
   intro he;have hh:=add_cancel_left A C _ _ _ he;subst a;exact lt_irrefl A C _ hi
 have hh:appendHit3447 A P mx k a B (A.add (appendBase3447 A mx k) i)↔(M).bit i B:=by
   constructor
   · rintro ⟨l,_,he,hb⟩
     have h:=add_cancel_left A C _ _ _ he
     subst l;exact hb
   · intro hb;exact ⟨i,hi,rfl,hb⟩
 have hr:appendRange3447 A mx k a (A.add (appendBase3447 A mx k) i):=⟨i,hi,rfl⟩
 simp [AppendV,nOneNe A P,hne,hh,hr]

#print axioms appendRangeZero3447
#print axioms appendZero3447
#print axioms appendRangeNext3447
#print axioms appendHitNext3447
#print axioms appendNoRangeEnd3447
#print axioms appendNoHitEnd3447
#print axioms appendWrite3447
#print axioms appendSeal3447
#print axioms appendPayload3447
end ATG.PAResearch.ROOT3447
