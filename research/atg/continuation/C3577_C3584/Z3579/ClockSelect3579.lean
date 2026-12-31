import StateCheck3579
import ClockTick3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem actualClockSelect3579(raw:List Bool)(a0 w0 w1 tr:Nat)(n T start ip W F x k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M interpreterStart3563) ip W H0 V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)(htr:tr≤1)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (A.succ (tickTime3579 A start k)) T)
 (hHead:H0 (num M 4)=A.succ (A.add x k))(hCode:V (num M 3) (H0 (num M 3))=num M 2)
 (hSep:V (num M 4) (A.succ (A.add x k))=num M 2)
 (hLive:V (num M 4) x=num M 1)
 (hZero:∀h,ltP A x h→leP A h (A.add x k)→V (num M 4) h=num M 0)
 (hv0:V (num M 0) (H0 (num M 0))=num M w0)(hv1:V (num M 1) (H0 (num M 1))=num M w1)
 (hv4:V (num M 4) (A.succ (A.succ (A.add x k)))=num M tr)
 (hTable:OClockRows3579 raw)(hSel:OStateCheckRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (tickTime3579 A start k))
 (num M (selectorState3579 a0 w0 w1 tr)) ip W
  (atHead3555 A P (atHead3555 A P H0 4 (A.succ (A.succ (A.add x k)))) 3 (A.succ (H0 (num M 3))))
  (spentClockV3579 A P V x):=by
 have hi:ltP A (tickTime3579 A start k) T:=(succ_le_lt A C _ _).mp hPay
 have hf:=actualClockTick3579 A P raw a0 n T start ip W F x k H0 V hTrace hBase ha hInput hIp
   (lt_le A _ _ hi) hHead hCode hSep hLive hZero hTable
 let H:=atHead3555 A P (atHead3555 A P H0 4 (A.succ (A.succ (A.add x k)))) 3 (A.succ (H0 (num M 3)))
 let U:=spentClockV3579 A P V x
 have h04:num M 0≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 have h03:num M 0≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h14:num M 1≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 have h13:num M 1≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h43:num M 4≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h0':U (num M 0) (H (num M 0))=num M w0:=by simpa [H,U,atHead3555,spentClockV3579,h04,h03] using hv0
 have h1':U (num M 1) (H (num M 1))=num M w1:=by simpa [H,U,atHead3555,spentClockV3579,h14,h13] using hv1
 have hn:A.succ (A.succ (A.add x k))≠x:=by
   intro he
   have hl:ltP A x (A.succ (A.succ (A.add x k))):=le_lt_trans A C _ _ _
     (add_ge_left A _ _) (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))
   rw [he] at hl;exact lt_irrefl A C _ hl
 have h4':U (num M 4) (H (num M 4))=num M tr:=by simpa [H,U,atHead3555,spentClockV3579,h43,hn] using hv4
 exact actualStateCheck3579 A P raw a0 w0 w1 tr n T (tickTime3579 A start k) ip W F H U hTrace hi hf ha hw0 hw1 htr hInput hIp h0' h1' h4' hSel
#print axioms actualClockSelect3579
end ATG.PAResearch.Z3579
