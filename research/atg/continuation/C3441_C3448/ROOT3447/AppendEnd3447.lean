import AppendCells3447
import GrammarTape3435
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.Z3435
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem appendFirstEnd3447(mx k F c r B:A.α)(hr:leP A r mx):
 AppendV A P mx k F c r A.zero B A.zero (num M 1) (A.add (appendBase3447 A mx k) A.zero)=num M 2:=by
 rw [(C).add0,appendZero3447 A P]
 exact countRightDelimiter3439 A P mx k F c r hr
include P in
theorem appendLaterEnd3447(mx k F c r a B:A.α)(hr:leP A r mx)(ha:ltP A A.zero a):
 AppendV A P mx k F c r a B A.zero (num M 1) (A.add (appendBase3447 A mx k) a)=A.zero:=by
 have hp:=add_lt_mono_left A C _ _ (appendBase3447 A mx k) ha
 rw [(C).add0] at hp
 have hfar:ltP A r (A.add (appendBase3447 A mx k) a):=le_lt_trans A C _ _ _ hr
    (lt_trans A C _ _ _ (lt_self_succ A C mx) (lt_trans A C _ _ _ (queryBeyond A P mx k) hp))
 have hn:¬leP A (A.add (appendBase3447 A mx k) a) r:=lt_not_le A C _ _ hfar
 have hzero:=queryTailBlank3435 A P mx k F (oneA A) _ hp
 simp [AppendV,nOneNe A P,zeroNotOne A P,appendNoHitEnd3447 A P,appendNoRangeEnd3447 A P,CountV,hn,hzero]
include P in
theorem appendEndRead3447(mx k F c r a B:A.α)(hr:leP A r mx):
 AppendV A P mx k F c r a B A.zero (num M 1) (A.add (appendBase3447 A mx k) a)=
 if a=A.zero then num M 2 else A.zero:=by
 by_cases ha:a=A.zero
 · subst a;simpa using appendFirstEnd3447 A P mx k F c r B hr
 · obtain ⟨i,hi⟩:=(zero_or_succ A C a).resolve_left ha
   have hlt:ltP A A.zero a:=hi.symm ▸ succ_pos A C i
   simp [ha,appendLaterEnd3447 A P mx k F c r a B hr hlt]
#print axioms appendFirstEnd3447
#print axioms appendLaterEnd3447
#print axioms appendEndRead3447
end ATG.PAResearch.ROOT3447
