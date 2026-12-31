import ActualCleanup3555
namespace ATG.PAResearch.Z3563
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def capCopy3563:Nat:=110
def stateZero3563:Nat:=123
def clearCapEnd3563:Nat:=132
def clearCapBack3563:Nat:=149
def interpreterStart3563:Nat:=182
def OCapRows3563(raw:List Bool):Prop:=
 (∀tr,tr<2→StdLaneRow3555 raw 2202 12 capBack3555 1 tr capBack3555 1 tr false (fun j=>if j=1 then 0 else 1))∧
 StdLaneRow3555 raw 2202 12 capBack3555 1 2 capCopy3563 1 0 false (fun j=>if j=1 then 2 else 1)∧
 StdLaneRow3555 raw 2202 12 capCopy3563 1 1 capCopy3563 4 1 true (laneMoves3555 1 2 4 2)∧
 StdLaneRow3555 raw 2202 12 capCopy3563 1 2 stateZero3563 4 2 true (laneMoves3555 4 2 1 1)∧
 StdLaneRow3555 raw 2202 12 stateZero3563 4 0 clearCapEnd3563 4 0 true (laneMoves3555 4 0 1 1)∧
 StdLaneRow3555 raw 2202 12 clearCapEnd3563 1 2 clearCapBack3563 1 0 true (laneMoves3555 1 0 4 1)∧
 StdLaneRow3555 raw 2202 12 clearCapBack3563 1 0 clearCapBack3563 1 0 true (laneMoves3555 1 0 4 1)∧
 StdLaneRow3555 raw 2202 12 clearCapBack3563 1 1 clearCapBack3563 1 0 true (laneMoves3555 1 0 4 1)

include P in
theorem actualCapEntry3563(raw:List Bool)(n T start W F a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M capBack3555) W H0 V)
 (hH:H0 (num M 1)=a)(hPaid:leP A (A.succ (A.add start a)) T)
 (hLeft:V (num M 1) A.zero=num M 2)
 (hRead:∀h,ltP A A.zero h→leP A h a→V (num M 1) h=num M 1)
 (hTable:OCapRows3563 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.succ (A.add start a)) (num M capCopy3563) W
 (atHead3555 A P H0 1 (A.succ A.zero)) V:=by
 have hlt:ltP A (A.add start a) T:=(succ_le_lt A C _ _).mp hPaid
 have hf:=actualRewindAll3555 A P raw 2202 12 capBack3555 1 false (fun tr=>tr<2)
   n T start W F a H0 V (by decide) (by decide) hTrace hBase hH (lt_le A _ _ hlt)
   (fun h hp ha=>⟨1,by decide,hRead h hp ha⟩) hTable.1
 have hm:moveI M A.zero (A.succ A.zero) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hf':=laneStep3555 A P raw 2202 12 capBack3555 1 2 capCopy3563 1 0 false
   (fun j=>if j=1 then 2 else 1) n T (A.add start a) W F
   (atHead3555 A P H0 1 A.zero) (atHead3555 A P H0 1 (A.succ A.zero)) V
   (by decide) (by decide) (by decide) hTrace hlt hf
   (by simpa [atHead3555] using hLeft) hTable.2.1
   (fun j _=>laneHeadMove3555 A P H0 1 2 j _ _ hm)
 simpa [laneV3555,scEq3005 A P] using hf'
#print axioms actualCapEntry3563
end ATG.PAResearch.Z3563
