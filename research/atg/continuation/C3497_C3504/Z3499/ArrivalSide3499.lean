import TerminalRoute3499
import MergedVirtual3499
import ActionUnique3269
namespace ATG.PAResearch.Z3499
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3444 ATG.PAResearch.D3364 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Terminal arrival's finite side is forced by genuine movement and
-- the actually read destination trit, not an arbitrary cleanup flag.
include P in
theorem arrivalSideExact3499(k h h':A.α)(m:Fin 2)(oldside newside v':Nat)
 (hs:VirtualSide3444 A k h oldside)
 (hs':VirtualSide3444 A k h' newside)
 (hgo:goodSide newside v'=true)
 (hmove:moving3499 oldside (2*m.val)=true)
 (hm:inputMoveI M h h' (num M (2*m.val)) (sc M k)):
 arrivalSide3499 (2*m.val) v'=newside:=by
 have hmv:m.val=0∨m.val=1:=by have ht:=m.isLt;omega
 obtain ⟨h01,h02,h12⟩:=digitSeparation3269 A P
 have hone:(M).one=num M 1:=(zero_add A C _).symm
 rcases hs' with ⟨rfl,he⟩|⟨rfl,hh',hk'⟩|⟨rfl,he⟩
 · have hv:v'=2:=by simpa [goodSide] using hgo
   rw [hv]
   rcases hmv with hz|hz
   · simp [arrivalSide3499,hz]
   · exfalso
     rw [hz,show 2*1=2 by decide] at hm
     rcases hm with ⟨ha,_⟩|⟨ha,_⟩|⟨_,hm⟩
     · exact h02 ha.symm
     · rw [hone] at ha;have he:=numInj2981 A P ha;omega
     · rcases hm with ⟨hlim,heq⟩|⟨_,hmv⟩
       · have hh:h=A.zero:=heq.symm.trans he
         rw [scEq3005 A P,hh] at hlim
         exact pos_ne_zero A C _ (succ_pos A C k) hlim.symm
       · rw [scEq3005 A P,he] at hmv
         exact pos_ne_zero A C _ (succ_pos A C h) hmv.symm
 · have hv:v'<2:=by simpa [goodSide] using hgo
   simp [arrivalSide3499,show v'≠2 by omega]
 · have hv:v'=2:=by simpa [goodSide] using hgo
   rw [hv]
   rcases hmv with hz|hz
   · exfalso
     rw [hz,show 2*0=0 by decide] at hm
     rcases hm with ⟨_,hm⟩|⟨ha,_⟩|⟨ha,_⟩
     · rcases hm with ⟨_,hz'⟩|hp
       · exact pos_ne_zero A C _ (succ_pos A C k) (he.symm.trans hz')
       · rw [scEq3005 A P,he] at hp
         have hle:leP A h (A.succ k):=by
           rcases hs with ⟨_,rfl⟩|⟨_,_,hh⟩|⟨_,rfl⟩
           · exact zero_le A C _
           · exact le_trans A C _ _ _ hh (lt_le A _ _ (lt_self_succ A C k))
           · exact le_refl A C _
         rw [hp] at hle
         exact lt_not_le A C _ _ (lt_self_succ A C _) hle
     · rw [hone] at ha;have he:=numInj2981 A P ha;omega
     · exact h02 ha
   · simp [arrivalSide3499,hz]

#print axioms arrivalSideExact3499
end ATG.PAResearch.Z3499
