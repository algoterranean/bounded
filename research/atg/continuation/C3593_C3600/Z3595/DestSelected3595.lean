import DestFinish3595
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def liveDestTime3595(start d:A.α):A.α:=destFinishTime3595 A (pairPos3587 A start d) d
include P in
theorem liveDestTimeExact3595(start d:A.α):
 liveDestTime3595 A start d=A.add start (A.add (A.add (A.add d d) d) (num M 3)):=by
 unfold liveDestTime3595 pairPos3587
 rw [destFinishTimeExact3595 A P,add_assoc A C start,add_assoc A C (A.add d d)]
-- Complete live selected destination decoding (old unary state already
-- erased and pointer at first state position). Physical read01^d,
-- read10 terminator, rewind d ones and enter actual action-reader0.
include P in
theorem actualLiveDest3595(raw:List Bool)(a0:Nat)(n T start ip W F code S d:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (destRead3595 0)) ip W H0 V)
 (ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH3:H0 (num M 3)=code)(hH4:H0 (num M 4)=A.succ S)
 (hPay:leP A (liveDestTime3595 A start d) T)
 (hRead:∀k,ltP A k d→V (num M 3) (pairPos3587 A code k)=num M 0∧
    V (num M 3) (A.succ (pairPos3587 A code k))=num M 1)
 (hTerm1:V (num M 3) (pairPos3587 A code d)=num M 1)
 (hTerm0:V (num M 3) (A.succ (pairPos3587 A code d))=num M 0)
 (hLeft:V (num M 4) S=num M 2)(hRows:ODestRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (liveDestTime3595 A start d) (num M (actRead3595 0 0)) ip W
 (destHeads3595 A P H0 (A.succ (A.succ (pairPos3587 A code d))) S)
 (destPatch3595 A P (capV3563 A P V (A.succ S) d) (A.succ (A.add S d)) 0):=by
 let t:=pairPos3587 A start d
 have hEnd:leP A t T:=by
   apply le_trans A C _ _ _ _ hPay
   rw [liveDestTime3595,destFinishTimeExact3595 A P];exact add_ge_left A _ _
 have hf:=actualDestRun3595 A P raw a0 n T start ip W F code (A.succ S) d H0 V hTrace hBase ha hInput hIp hH3 hH4 hEnd hRead hRows
 let H1:=destHeads3595 A P H0 (pairPos3587 A code d) (A.add (A.succ S) d)
 let V1:=capV3563 A P V (A.succ S) d
 have hH1:H1 (num M 3)=pairPos3587 A code d:=by simp [H1,destHeads3595]
 have hH1':H1 (num M 4)=A.succ (A.add S d):=by simp [H1,destHeads3595,numEq3370 A P,succ_add A C]
 have hne:num M 3≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 have hTerm1':V1 (num M 3) (pairPos3587 A code d)=num M 1:=by simpa [V1,capV3563,CapWritten3563,hne] using hTerm1
 have hTerm0':V1 (num M 3) (A.succ (pairPos3587 A code d))=num M 0:=by simpa [V1,capV3563,CapWritten3563,hne] using hTerm0
 have hNL:¬leP A (A.succ S) S:=lt_not_le A C _ _ (lt_self_succ A C _)
 have hLeft':V1 (num M 4) S=num M 2:=by simpa [V1,capV3563,CapWritten3563,hNL] using hLeft
 have hUnary:∀h,ltP A S h→leP A h (A.add S d)→V1 (num M 4) h=num M 1:=by
   intro h hh hd
   have he:CapWritten3563 A P (num M 4) h (A.succ S) d:=⟨rfl,(succ_le_lt A C _ _).mpr hh,by
     rw [succ_add A C];exact (lt_succ_le A C _ _).mpr hd⟩
   simp [V1,capV3563,he]
 have hf':=actualDestFinish3595 A P raw 0 a0 n T t ip W F (pairPos3587 A code d) S d H1 V1
   hTrace hf (by decide) ha hInput hIp hPay hH1 hH1' hTerm1' hTerm0' hLeft' hUnary hRows
 rw [destHeadsPatch3595 A P] at hf'
 exact hf'
#print axioms liveDestTimeExact3595
#print axioms actualLiveDest3595
end ATG.PAResearch.Z3595
