import BlockFrames3611
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3603
open ATG.PAResearch.Z3523 ATG.PAResearch.Z3531
open Arithmetic (beta)
open ATG.TwoSorted PaperI.NativeFormula
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem blockIndexSucc3619(k:A.α):
 sourceAt3603 A P (A.mul k (num M 36)) 36=A.mul (A.succ k) (num M 36):=by
 unfold sourceAt3603;rw [succ_mul A C]
include P in
theorem blockIndexRange3619(q k:A.α)(hk:ltP A k q)(j:Nat)(hj:j<36):
 ltP A (sourceAt3603 A P (A.mul k (num M 36)) j) (A.mul q (num M 36)):=by
 have hj':ltP A (num M j) (num M 36):=by
   apply ((le_lt_or_eq A C _ _).mp (numMono2965 A P j 36 (by omega))).resolve_right
   intro he;have hh:=numInj2981 A P he;omega
 have h:=add_lt_mono_left A C _ _ (A.mul k (num M 36)) hj'
 change ltP A (sourceAt3603 A P (A.mul k (num M 36)) j) (sourceAt3603 A P (A.mul k (num M 36)) 36) at h
 rw [blockIndexSucc3619 A P] at h
 apply lt_le_trans A C _ _ _ h
 rw [mul_comm A C (A.succ k),mul_comm A C q]
 exact mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hk)
include P in
theorem blockPaidMono3619(q da dc oa oc start N k T:A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hN:leP A N q)(hk:leP A k N)
 (hPay:leP A (blockNow3611 A start N (beta (expanded A C) oa oc (A.mul N (num M 36)))) T):
 leP A (blockNow3611 A start k (beta (expanded A C) oa oc (A.mul k (num M 36)))) T:=by
 have h1:=mul_mono_left A C _ _ (num M 36) hk
 have h2:=mul_mono_left A C _ _ (num M 36) hN
 rw [mul_comm A C (num M 36) k,mul_comm A C (num M 36) N] at h1
 rw [mul_comm A C (num M 36) N,mul_comm A C (num M 36) q] at h2
 have hm:=offsetsMono3531 A P _ da dc q oa oc ho _ _ h1 h2
 unfold blockNow3611 at *
 apply le_trans A C _ _ _ _ hPay
 apply le_trans A C _ (A.add (A.add start N) (beta (expanded A C) oa oc (A.mul k (num M 36)))) _
 · rw [add_comm A C (A.add start k),add_comm A C (A.add start N)]
   exact add_mono_left A C _ _ _ (add_mono_left A C _ _ _ hk)
 · exact add_mono_left A C _ _ _ hm
#print axioms blockPaidMono3619
#print axioms blockIndexSucc3619
#print axioms blockIndexRange3619
end ATG.PAResearch.Z3619
