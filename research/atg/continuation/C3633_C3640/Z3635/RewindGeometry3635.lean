import MacroGeometry3635
import ActionCells3627
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3379 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem selectedPrepBelow3635(V:A.α→A.α→A.α)(S N d p:A.α)(hp:leP A p S):
 selectedPrepV3603 A P V S N d (num M 4) p=V (num M 4) p:=by
 have h0:¬ltP A S p:=fun h=>lt_not_le A C _ _ h hp
 have h1:¬leP A (A.succ S) p:=fun h=>h0 ((succ_le_lt A C _ _).mp h)
 have h2:p≠A.succ (A.add S d):=by
   intro he;apply h0;rw [he];exact le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _)
 simp [selectedPrepV3603,destPatch3595,capV3563,CapWritten3563,stateEraseV3603,StateErased3603,h0,h1,h2]

include P in
theorem selectedEndCode3635(q da dc oa oc r count:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)(hr:ltP A r count):
 pairPos3587 A (actionBase3587 A (A.succ (beta E oa oc r)) (unaryDest3531 A q (beta E da dc r))) (num M 6)=
 A.succ (beta E oa oc (A.succ r)):=by
 rw [←physicalOffsetAdvance3587 A P q da dc oa oc count r ho hr]
 unfold skipEnd3587 lastAction3587 afterTag3587
 rw [pairPosNumSucc3587 A P]

include P in
theorem expandedBinary3635(V:A.α→A.α→A.α)(L p h:A.α)
 (hCode:PhysicalExpandedBits3587 A P V L p)(hpos:ltP A A.zero h)(hle:leP A h L):
 V (num M 3) h=num M 0∨V (num M 3) h=num M 1:=by
 have hn:h≠A.zero:=fun he=>lt_irrefl A C _ (he ▸ hpos)
 obtain ⟨j,hj⟩:=(zero_or_succ A C h).resolve_left hn
 subst h
 obtain ⟨idx,hi⟩:((ltP A j L)):= (succ_le_lt A C _ _).mp hle
 have he:=hCode j idx ⟨idx,hi⟩ hi
 by_cases hb:(M).bit idx p
 · exact Or.inr (by simpa [hb] using he)
 · exact Or.inl (by simpa [hb,show num M 0=A.zero from rfl] using he)

include P in
theorem expandedCurrent3635(V:A.α→A.α→A.α)(L p off:A.α)
 (hCode:PhysicalExpandedBits3587 A P V L p)(hEnd:V (num M 3) (A.succ L)=num M 2)
 (hOff:leP A off L):
 ∃u:Nat,u≤2∧V (num M 3) (A.succ off)=num M u:=by
 rcases (le_lt_or_eq A C _ _).mp hOff with hlt|he
 · rcases expandedBinary3635 A P V L p (A.succ off) hCode
     (le_lt_trans A C _ _ _ (zero_le A C _) (lt_self_succ A C _)) ((succ_le_lt A C _ _).mpr hlt) with h|h
   · exact ⟨0,by decide,h⟩
   · exact ⟨1,by decide,h⟩
 · subst off;exact ⟨2,by decide,hEnd⟩

#print axioms selectedPrepBelow3635
#print axioms selectedEndCode3635
#print axioms expandedBinary3635
#print axioms expandedCurrent3635
end ATG.PAResearch.Z3635
