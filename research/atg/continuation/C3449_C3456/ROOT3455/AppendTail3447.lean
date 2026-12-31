import AppendEnd3447
import AppendPreserve3447
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.Z3435 ATG.PAResearch.A3377
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem appendTail3447(mx k F c r a B sealed p:A.α)(hr:leP A r mx)
 (hp:ltP A (A.add (appendBase3447 A mx k) a) p):
 AppendV A P mx k F c r a B sealed (num M 1) p=A.zero:=by
 have hne:p≠A.add (appendBase3447 A mx k) a:=by intro he;exact lt_irrefl A C _ (he ▸ hp)
 have hrange:¬appendRange3447 A mx k a p:=by
   rintro ⟨i,hi,he⟩
   have hh:=add_lt_mono_left A C _ _ (appendBase3447 A mx k) hi
   rw [←he] at hh
   exact lt_irrefl A C _ (lt_trans A C _ _ _ hp hh)
 have hhit:¬appendHit3447 A P mx k a B p:=by
   rintro ⟨i,hi,he,_⟩;exact hrange ⟨i,hi,he⟩
 have hbase:ltP A (appendBase3447 A mx k) p:=le_lt_trans A C _ _ _ (add_ge_left A _ _) hp
 have hfar:ltP A r p:=le_lt_trans A C _ _ _ hr
   (lt_trans A C _ _ _ (lt_self_succ A C mx) (lt_trans A C _ _ _ (queryBeyond A P mx k) hbase))
 have hn:¬leP A p r:=lt_not_le A C _ _ hfar
 have hzero:=queryTailBlank3435 A P mx k F (oneA A) p hbase
 simp [AppendV,nOneNe A P,hne,hrange,hhit,CountV,hn,hzero]
include P in
theorem appendMeta3447(mx k F c r a B sealed p:A.α)(hp:leP A p mx):
 AppendV A P mx k F c r a B sealed (num M 1) p=CountV A P mx k F c r (num M 1) p:=by
 apply appendBefore3447 A P
 exact le_lt_trans A C _ _ _ hp (lt_trans A C _ _ _ (lt_self_succ A C mx) (queryBeyond A P mx k))
include P in
theorem appendTailPhysical3447(q b n T row s ip h0 h1 mx k F c r a B sealed out W:A.α)
 (hr:leP A r mx)(hf:AppendFrame A P q b n T row s ip h0 h1 mx k F c r a B sealed out W):
 ∀p,leP A p T→ltP A (A.add (appendBase3447 A mx k) a) p→
 pairAtI M W (sCellAt M q b n T row (num M 1) p) A.zero:=by
 intro p hpt hp
 have h:= (hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 p hpt
 rw [appendTail3447 A P _ _ _ _ _ _ _ _ _ hr hp] at h
 exact h
#print axioms appendTail3447
#print axioms appendMeta3447
#print axioms appendTailPhysical3447
end ATG.PAResearch.ROOT3447
