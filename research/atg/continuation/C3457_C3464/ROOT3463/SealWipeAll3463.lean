import WipeInduct3463
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def sealWipeTime3463(start c:A.α):A.α:=A.succ (A.add (A.succ start) c)
include P in
theorem sealWipeExit3463(ρ:A.Env)(q b n T start e W F mx k U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hpay:leP A (sealWipeTime3463 A start c) T)
 (hr:leP A r mx)(ho:leP A out T)(hbit:(M).bit a B)
 (hf:AppendFrame A P q b n T start (num M 20) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx k) (A.succ a)) mx k U c r (A.succ a) B A.zero out W):
 ClearFrame A P q b n T (sealWipeTime3463 A start c) (num M 22) (A.succ n) (A.add (appendBase3447 A mx k) a) mx k U r (A.succ a) B out W:=by
 have hEnd:ltP A (A.add (A.succ start) c) T:=(succ_le_lt A C _ _).mp hpay
 have ht:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd))
 have h:=sealOut3463 A P ρ q b n T start e W F mx k U c r a B out ctx ht hr ho hf
 rw [scEq3005 A P] at h
 exact wipeExit3463 A P ρ q b n T (A.succ start) e W F mx k U c r a B out ctx hEnd ho hbit h
#print axioms sealWipeExit3463
end ATG.PAResearch.ROOT3463
