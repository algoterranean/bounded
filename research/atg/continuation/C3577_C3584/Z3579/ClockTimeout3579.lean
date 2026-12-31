import ClockTick3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def timeoutTime3579(start a:A.α):A.α:=A.succ (A.add (A.succ start) a)
include P in
theorem timeoutTimeExact3579(start a:A.α):
 timeoutTime3579 A start a=A.add start (A.add a (num M 2)):=by
 unfold timeoutTime3579
 rw [numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C]
-- Genuine clock exhaustion returns to the actual reset route 203, NOT
-- a terminal negative decision, and never modifies the physical data.
include P in
theorem actualClockTimeout3579(raw:List Bool)(a0:Nat)(n T start ip W F x a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M interpreterStart3563) ip W H0 V)
 (ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (timeoutTime3579 A start a) T)
 (hHead:H0 (num M 4)=A.succ (A.add x a))
 (hSep:V (num M 4) (A.succ (A.add x a))=num M 2)
 (hLeft:V (num M 4) x=num M 2)
 (hZero:∀h,ltP A x h→leP A h (A.add x a)→V (num M 4) h=num M 0)
 (hTable:OClockRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (timeoutTime3579 A start a) (num M clockTimeout3579) ip W
  (atHead3555 A P H0 4 x) V:=by
 let L:=A.add x a
 let S:=A.succ L
 let t1:=A.succ start
 let t2:=A.add t1 a
 have p2:ltP A t2 T:=(succ_le_lt A C _ _).mp hPay
 have p1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ p2)
 have p0:ltP A start T:=(succ_le_lt A C _ _).mp p1
 have heH:atHead3555 A P H0 4 S=H0:=by
   funext j;by_cases hj:j=num M 4 <;> simp [atHead3555,hj,hHead,S,L]
 have hmL(y:A.α):moveI M (A.succ y) y (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 let H1:=atHead3555 A P H0 4 L
 have hf1:=laneStep3579 A P raw 2202 12 interpreterStart3563 a0 4 2 clock3579 4 0 false (clockMove3579 0)
   n T start ip W F H0 H1 V (by decide) (by decide) (by decide) hTrace p0 hBase hInput hIp (by rw [hHead];exact hSep)
   (hTable.1 a0 2 ha (by decide))
   (fun j _=>by simpa [heH,H1,clockMove3579,S] using laneHeadMove3555 A P H0 4 0 j S L (hmL L))
 have hf1':Frame3378 A P (num M 2202) (num M 12) n T t1 (num M clock3579) ip W H1 V:=by
   simpa [t1,scEq3005 A P,laneV3555] using hf1
 have hReadL:∀j h,ltP A j a→A.add j h=L→h≠A.zero∧V (num M 4) h=num M 0:=by
   intro j h hj he
   obtain ⟨h1,h2⟩:=leftClockRange3579 A P x a j h hj he
   exact ⟨fun hz=>lt_not_le A C _ _ h1 (by rw [hz];exact zero_le A C _),hZero h h1 h2⟩
 have hf2:=actualClockScan3579 A P false raw 2202 12 clock3579 a0 n T t1 ip W F L a x H1 V
   (by decide) hTrace hf1' hInput hIp (by simp [H1,atHead3555]) (lt_le A _ _ p2)
   (add_comm A C _ _) hReadL (hTable.2.1 a0 ha)
 let H2:=atHead3555 A P H0 4 x
 have hMerge:atHead3555 A P H1 4 x=H2:=by
   funext j;by_cases hj:j=num M 4 <;> simp [H1,H2,atHead3555,hj]
 rw [hMerge] at hf2
 have hf3:=laneStep3579 A P raw 2202 12 clock3579 a0 4 2 clockTimeout3579 4 0 false (fun _=>1)
   n T t2 ip W F H2 H2 V (by decide) (by decide) (by decide) hTrace p2 hf2 hInput hIp
   (by simpa [H2,atHead3555] using hLeft) (hTable.2.2.2.2.2 a0 ha)
   (fun j _=>Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
 simpa [timeoutTime3579,t2,t1,scEq3005 A P,laneV3555] using hf3
#print axioms timeoutTimeExact3579
#print axioms actualClockTimeout3579
end ATG.PAResearch.Z3579
