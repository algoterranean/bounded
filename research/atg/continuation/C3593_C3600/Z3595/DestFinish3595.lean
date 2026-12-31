import ClockTick3579
import ActualDestRun3595
import StateEcho3595
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def destFinishTime3595(start d:A.α):A.α:=A.succ (A.add (A.succ (A.succ start)) d)
include P in
theorem destFinishTimeExact3595(start d:A.α):
 destFinishTime3595 A start d=A.add start (A.add d (num M 3)):=by
 unfold destFinishTime3595
 rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C]
-- The genuine selected destination terminator writes a trailing zero,
-- rewinds the newly written unary destination, then enters action read0.
-- Handles live or terminal tag, with actual already-written unary
-- layout and exact source input unchanged.
include P in
theorem actualDestFinish3595(raw:List Bool)(tag a0:Nat)(n T start ip W F p S d:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (destRead3595 tag)) ip W H0 V)
 (ht:tag≤2)(ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (destFinishTime3595 A start d) T)
 (hH3:H0 (num M 3)=p)(hH4:H0 (num M 4)=A.succ (A.add S d))
 (hHigh:V (num M 3) p=num M 1)(hLow:V (num M 3) (A.succ p)=num M 0)
 (hLeft:V (num M 4) S=num M 2)
 (hUnary:∀h,ltP A S h→leP A h (A.add S d)→V (num M 4) h=num M 1)
 (hRows:ODestRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (destFinishTime3595 A start d) (num M (actRead3595 tag 0)) ip W
 (atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 S)
 (destPatch3595 A P V (A.succ (A.add S d)) 0):=by
 let L:=A.add S d
 let t1:=A.succ (A.succ start)
 let t2:=A.add t1 d
 have h2:ltP A t2 T:=(succ_le_lt A C _ _).mp hPay
 have h1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2)
 have hRew:rewState3595 tag<2202:=by unfold rewState3595;omega
 have hRead:actRead3595 tag 0<2202:=(actStatesBound3595 tag 0 0 ht (by decide) (by decide)).1
 have hmL:moveI M (A.succ L) L (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hf1:=actualDestToken3595 A P raw tag a0 1 0 (rewState3595 tag) 0 0
   n T start ip W F p (A.succ L) L H0 V hTrace hBase ht ha (by decide) (by omega) hInput hIp h1 hH3 hH4 hHigh hLow hmL hRows (hRows.2.2.1 tag a0 ht ha)
 let H1:=atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 L
 let V1:=destPatch3595 A P V (A.succ L) 0
 have hReadL:∀j h,ltP A j d→A.add j h=L→h≠A.zero∧V1 (num M 4) h=num M 1:=by
   intro j h hj he
   obtain ⟨h1,h2⟩:=leftClockRange3579 A P S d j h hj he
   have hn:h≠A.succ L:=by intro hx;rw [hx] at h2;exact lt_not_le A C _ _ (lt_self_succ A C _) h2
   exact ⟨fun hz=>lt_not_le A C _ _ h1 (by rw [hz];exact zero_le A C _),by simpa [V1,destPatch3595,hn] using hUnary h h1 h2⟩
 have hf2:=actualStateEcho3595 A P false raw 2202 12 (rewState3595 tag) a0 1 n T t1 ip W F L d S H1 V1
   hRew hTrace hf1 hInput hIp (by simp [H1,atHead3555]) (lt_le A _ _ h2)
   (add_comm A C _ _) hReadL (hRows.2.2.2.1 tag a0 ht ha)
 rw [pairHeadMerge3587 A P] at hf2
 let H2:=atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 S
 have hn:S≠A.succ L:=fun he=>lt_irrefl A C _ (he ▸ le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _))
 have hL:V1 (num M 4) (H2 (num M 4))=num M 2:=by
   simpa [V1,H2,destPatch3595,atHead3555,hn] using hLeft
 have hf3:=laneStep3579 A P raw 2202 12 (rewState3595 tag) a0 4 2 (actRead3595 tag 0) 4 0 false (fun _=>1)
   n T t2 ip W F H2 H2 V1 hRew (by omega) (by decide) hTrace h2 hf2 hInput hIp hL
   (hRows.2.2.2.2 tag a0 ht ha) (fun j _=>Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
 simpa [destFinishTime3595,t2,t1,laneV3555,scEq3005 A P] using hf3
#print axioms destFinishTimeExact3595
#print axioms actualDestFinish3595
end ATG.PAResearch.Z3595
