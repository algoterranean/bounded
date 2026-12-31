import ReverseToken3473
import UnitPattern3459
namespace ATG.PAResearch.A3473
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3377 ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def off3473(j:A.α)(k:Nat):A.α:=A.add (A.mul (num M 3) j) (num M k)
noncomputable def pos3473(mx K j:A.α)(k:Nat):A.α:=A.add (appendBase3447 A mx K) (off3473 A P j k)

include P in
theorem offSucc3473(j:A.α)(k:Nat):off3473 A P j (k+1)=A.succ (off3473 A P j k):=by
 unfold off3473;rw [numSucc2973 A P k,(C).addS]
include P in
theorem posSucc3473(mx K j:A.α)(k:Nat):pos3473 A P mx K j (k+1)=A.succ (pos3473 A P mx K j k):=by
 unfold pos3473;rw [offSucc3473 A P,(C).addS]
include P in
theorem pos3_3473(mx K j:A.α)(k:Nat):pos3473 A P mx K j (k+3)=s3 A (pos3473 A P mx K j k):=by
 unfold s3;rw [show k+3=(k+2)+1 by omega,posSucc3473 A P,show k+2=(k+1)+1 by omega,posSucc3473 A P,posSucc3473 A P]

include P in
theorem offNext3473(j:A.α)(k:Nat):off3473 A P (A.succ j) k=off3473 A P j (3+k):=by
 unfold off3473
 rw [(C).mulS,add_assoc A C,←numAdd2973 A P]
include P in
theorem posNext3473(mx K j:A.α)(k:Nat):pos3473 A P mx K (A.succ j) k=pos3473 A P mx K j (3+k):=by
 unfold pos3473;rw [offNext3473 A P]
include P in
theorem offBitEq3473(j:A.α)(k o:Nat):
 off3473 A P j (k+o)=A.add (num M k) (A.add (A.mul (num M 3) j) (num M o)):=by
 unfold off3473
 rw [numAdd2973 A P,←add_assoc A C,add_comm A C (A.mul (num M 3) j) (num M k),add_assoc A C]

include P in
theorem offLt3473(j v:A.α)(k:Nat)(hj:leP A j (A.succ v))(hk:k<12):
 ltP A (off3473 A P j k) (unitLength3459 A P v):=by
 rw [unitLengthStrokes3459 A P]
 unfold off3473
 have h1:=add_lt_mono_left A C _ _ (A.mul (num M 3) j) (numeralLt A P k 12 hk)
 have h2:=mul_mono_left A C _ _ (num M 3) hj
 have hh:=add_mono_left A C _ _ (num M 12) h2
 rw [add_comm A C (num M 12),add_comm A C (num M 12)] at hh
 exact lt_le_trans A C _ _ _ h1 hh

include P in
theorem readPos3473(mx K U r B j v:A.α)(k:Nat)(hj:leP A j (A.succ v))(hk:k<12):
 ClearV A P mx K U r (unitLength3459 A P v) B (num M 1) (pos3473 A P mx K j k)=
  if (M).bit (off3473 A P j k) B then num M 1 else A.zero:=
 clearAppendedData3455 A P _ _ _ _ _ _ _ (offLt3473 A P j v k hj hk)

include P in
theorem readStroke3473(mx K U r B j v:A.α)(o:Nat)(ho:o<3)(hj:ltP A j (A.succ v))(hu:UnitWord3459 A P v A.zero B):
 ClearV A P mx K U r (unitLength3459 A P v) B (num M 1) (pos3473 A P mx K j (6+o))=
  if o=0 then num M 1 else A.zero:=by
 rw [readPos3473 A P _ _ _ _ _ _ _ _ (lt_le A _ _ hj) (by omega),offBitEq3473 A P]
 rw [if_congr (unitStroke3459 A P v A.zero B j hu hj o ho) rfl rfl]

include P in
theorem readTerm3473(mx K U r B v:A.α)(o:Nat)(ho:o<3)(hu:UnitWord3459 A P v A.zero B):
 ClearV A P mx K U r (unitLength3459 A P v) B (num M 1) (pos3473 A P mx K (A.succ v) (6+o))=
  if o=0∨o=2 then num M 1 else A.zero:=by
 rw [readPos3473 A P _ _ _ _ _ _ _ _ (le_refl A C _) (by omega),offBitEq3473 A P]
 rw [if_congr (unitTermBits3459 A P v A.zero B hu o ho) rfl rfl]

include P in
theorem readClose3473(mx K U r B v:A.α)(o:Nat)(ho:o<3)(hu:UnitWord3459 A P v A.zero B):
 ClearV A P mx K U r (unitLength3459 A P v) B (num M 1) (pos3473 A P mx K (A.succ v) (9+o))=
  if o=2 then num M 1 else A.zero:=by
 rw [readPos3473 A P _ _ _ _ _ _ _ _ (le_refl A C _) (by omega),offBitEq3473 A P]
 have hh:=unitCloseBits3459 A P v A.zero B hu o ho
 rw [←offBitEq3473 A P (A.succ v) 6 (3+o),show 6+(3+o)=9+o by omega,offBitEq3473 A P] at hh
 rw [if_congr hh rfl rfl]

include P in
theorem readOpen3473(mx K U r B v:A.α)(k:Nat)(hk:k<6)(hu:UnitWord3459 A P v A.zero B):
 ClearV A P mx K U r (unitLength3459 A P v) B (num M 1) (pos3473 A P mx K A.zero k)=
  if k=4∨k=5 then num M 1 else A.zero:=by
 rw [readPos3473 A P _ _ _ _ _ _ _ _ (zero_le A C _) (by omega)]
 unfold off3473;rw [(C).mul0,zero_add A C]
 have h:=unitOpening3459 A P v A.zero B hu (Or.inl rfl) k hk
 rw [if_congr (by simpa using h : ((M).bit (num M k) B↔k=4∨k=5)) rfl rfl]

#print axioms pos3_3473
#print axioms posNext3473
#print axioms offLt3473
#print axioms readStroke3473
#print axioms readTerm3473
#print axioms readClose3473
#print axioms readOpen3473
end ATG.PAResearch.A3473
