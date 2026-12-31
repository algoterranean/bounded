import ActionSchedule3627
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem finalActWork3627(H:A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat)(base S n0 n1 no p:A.α)(j:Nat)(hj:j<2):
 actVAt3595 A P (actHeads3627 A P H base S n0 n1 no) V val 6 (num M j) p=
 if p=H (num M j) then num M (val j) else V (num M j) p:=by
 have h:j=0∨j=1:=by omega
 rcases h with rfl|rfl <;> simp [actVAt3595,actV3595,actHeads3627,numEq3370 A P]
include P in
theorem finalActOutput3627(H:A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat)(base S n0 n1 no p:A.α):
 actVAt3595 A P (actHeads3627 A P H base S n0 n1 no) V val 6 (num M 2) p=
 if 0<val 5∧p=H (num M 2) then num M (val 5-1) else V (num M 2) p:=by
 simp [actVAt3595,actV3595,actHeads3627,numEq3370 A P]
include P in
theorem finalActState3627(H:A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat)(base S n0 n1 no p:A.α):
 actVAt3595 A P (actHeads3627 A P H base S n0 n1 no) V val 6 (num M 4) p=V (num M 4) p:=by
 simp [actVAt3595,actV3595,actHeads3627,numEq3370 A P]
include P in
theorem selectedPrepWork3627(V:A.α→A.α→A.α)(S N d p:A.α)(j:Nat)(hj:j<4):
 selectedPrepV3603 A P V S N d (num M j) p=V (num M j) p:=by
 have hn:num M j≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 simp [selectedPrepV3603,destPatch3595,capV3563,CapWritten3563,stateEraseV3603,StateErased3603,hn]
include P in
theorem selectedPrepUnary3627(V:A.α→A.α→A.α)(S N d p:A.α)
 (hOld:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1)
 (hNew:∀h,ltP A (A.add S N) h→V (num M 4) h=A.zero)
 (hp:ltP A S p):
 selectedPrepV3603 A P V S N d (num M 4) p=
 if leP A p (A.add S d) then num M 1 else A.zero:=by
 -- The old unary state interval is erased, the new one is written,
 -- and a terminating zero explicitly follows the new interval.
 have hnot:¬(p=A.succ (A.add S d)∧leP A p (A.add S d)):=by
   intro he;rw [he.1] at he;exact lt_not_le A C _ _ (lt_self_succ A C _) he.2
 unfold selectedPrepV3603 destPatch3595 capV3563 CapWritten3563 stateEraseV3603 StateErased3603
 -- detailed interval equivalence handled after inspecting literal definitions
 by_cases h:p=A.succ (A.add S d)
 · subst p
   have hh:¬leP A (A.succ (A.add S d)) (A.add S d):=fun he=>lt_not_le A C _ _ (lt_self_succ A C _) he
   simp [hh,show num M 0=A.zero from rfl]
 · have hl:leP A (A.succ S) p:=(succ_le_lt A C _ _).mpr hp
   by_cases hle:leP A p (A.add S d)
   · have huu:ltP A p (A.add (A.succ S) d):=by rw [succ_add A C];exact (lt_succ_le A C _ _).mpr hle
     simp [h,hle,hl,huu]
   · have hlt:¬ltP A p (A.add (A.succ S) d):=by rw [succ_add A C];exact fun hh=>hle ((lt_succ_le A C _ _).mp hh)
     by_cases ho:leP A p (A.add S N)
     · simp [h,hle,hl,hlt,ho,hp]
     · have hltOld:ltP A (A.add S N) p:=by
         by_contra h;exact ho (not_lt_le A C _ _ h)
       have hv:=hNew p hltOld
       simp [h,hle,hl,hlt,ho,hp,hv]
#print axioms finalActWork3627
#print axioms finalActOutput3627
#print axioms finalActState3627
#print axioms selectedPrepWork3627
#print axioms selectedPrepUnary3627
end ATG.PAResearch.Z3627
