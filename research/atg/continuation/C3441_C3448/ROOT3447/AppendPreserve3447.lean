import AppendCells3447
import QueryRead3431
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.A3377
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem appendBefore3447(mx k F c r a B sealed j p:A.α)(hp:ltP A p (appendBase3447 A mx k)):
 AppendV A P mx k F c r a B sealed j p=CountV A P mx k F c r j p:=by
 have hne:∀i,p≠A.add (appendBase3447 A mx k) i:=by
   intro i he
   have hge:leP A (appendBase3447 A mx k) p:=by rw [he];exact add_ge_left A _ _
   exact lt_not_le A C _ _ hp hge
 have hr:¬appendRange3447 A mx k a p:=by rintro ⟨i,_,he⟩;exact hne i he
 have hh:¬appendHit3447 A P mx k a B p:=by rintro ⟨i,_,he,_⟩;exact hne i he
 by_cases hj:j=A.zero <;> simp [AppendV,CountV,hj,hr,hh,hne a]
include P in
theorem appendOriginal3447(mx k F c r a B sealed i:A.α)(hr:leP A r mx)(hi:ltP A i k):
 AppendV A P mx k F c r a B sealed (num M 1) (A.add (queryBase3431 A mx) i)=
 if (M).bit i F then num M 1 else A.zero:=by
 have hp:ltP A (A.add (queryBase3431 A mx) i) (appendBase3447 A mx k):=
   add_lt_mono_left A C _ _ _ hi
 rw [appendBefore3447 A P _ _ _ _ _ _ _ _ _ _ hp]
 exact countRawPayload3439 A P mx k F c r i hr hi
include P in
theorem appendLeftMarker3447(mx k F c r a B sealed:A.α)(hr:leP A r mx):
 AppendV A P mx k F c r a B sealed (num M 1) (A.succ mx)=num M 2:=by
 have hp:ltP A (A.succ mx) (appendBase3447 A mx k):=queryBeyond A P mx k
 rw [appendBefore3447 A P _ _ _ _ _ _ _ _ _ _ hp]
 exact countDelimiter3439 A P mx k F c r hr
include P in
theorem appendRightMarker3447(mx k F c r a B:A.α):
 AppendV A P mx k F c r a B (oneA A) (num M 1) (A.add (appendBase3447 A mx k) a)=num M 2:=by
 simp [AppendV,nOneNe A P]
include P in
theorem countToAppend3447(q b n T row s ip h0 h1 mx k F c r B out W:A.α):
 CountFrame A P q b n T row s ip h0 h1 mx k F c r out W↔
 AppendFrame A P q b n T row s ip h0 h1 mx k F c r A.zero B A.zero out W:=by
 unfold CountFrame AppendFrame
 have he:AppendV A P mx k F c r A.zero B A.zero=CountV A P mx k F c r:=by funext j p;exact appendZero3447 A P mx k F c r B j p
 rw [he]
include P in
theorem appendFullTape3447(q b n T row s ip h0 h1 mx k F c r a B out W:A.α)
 (hr:leP A r mx)(hpay:leP A (A.add (appendBase3447 A mx k) a) T)
 (hf:AppendFrame A P q b n T row s ip h0 h1 mx k F c r a B (oneA A) out W):
 pairAtI M W (sCellAt M q b n T row (num M 1) (A.succ mx)) (num M 2)∧
 (∀i,ltP A i k→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))
  (if (M).bit i F then num M 1 else A.zero))∧
 (∀i,ltP A i a→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (appendBase3447 A mx k) i))
  (if (M).bit i B then num M 1 else A.zero))∧
 pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (appendBase3447 A mx k) a)) (num M 2):=by
 obtain ⟨_,_,hCells⟩:=hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
 have hb:leP A (appendBase3447 A mx k) T:=le_trans A C _ _ _ (add_ge_left A _ _) hpay
 have hLeft:leP A (A.succ mx) T:=le_trans A C _ _ _ (lt_le A _ _ (queryBeyond A P mx k)) hb
 have hl:=hCells _ hLeft
 rw [appendLeftMarker3447 A P _ _ _ _ _ _ _ _ hr] at hl
 have hR:=hCells _ hpay
 rw [appendRightMarker3447 A P] at hR
 refine ⟨hl,?_,?_,hR⟩
 · intro i hi
   have hp:leP A (A.add (queryBase3431 A mx) i) T:=le_trans A C _ _ _ (add_mono_left A C _ _ _ (lt_le A _ _ hi)) hb
   have hx:=hCells _ hp
   rw [appendOriginal3447 A P _ _ _ _ _ _ _ _ _ hr hi] at hx
   exact hx
 · intro i hi
   have hp:leP A (A.add (appendBase3447 A mx k) i) T:=le_trans A C _ _ _ (add_mono_left A C _ _ _ (lt_le A _ _ hi)) hpay
   have hx:=hCells _ hp
   rw [appendPayload3447 A P _ _ _ _ _ _ _ _ _ hi] at hx
   exact hx
#print axioms appendBefore3447
#print axioms appendOriginal3447
#print axioms appendLeftMarker3447
#print axioms appendRightMarker3447
#print axioms countToAppend3447
#print axioms appendFullTape3447
end ATG.PAResearch.ROOT3447
