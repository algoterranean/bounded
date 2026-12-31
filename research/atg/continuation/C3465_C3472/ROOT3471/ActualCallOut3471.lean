import CallInductOut3471
import SealWipeAll3463
import OutputPrefixInduct3463
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3457
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def callTimeOut3471(start K a:A.α):A.α:=A.succ (A.succ (A.add start (A.add K a)))
include P in
theorem callOutPay3471(start K a T:A.α)(hp:leP A (callTimeOut3471 A start K a) T):
 ltP A (A.add start (A.add K a)) T∧ltP A (A.succ (A.add start (A.add K a))) T:=by
 have h2:ltP A (A.succ (A.add start (A.add K a))) T:=(succ_le_lt A C _ _).mp hp
 exact ⟨lt_trans A C _ _ _ (lt_self_succ A C _) h2,h2⟩
include P in
theorem actualCallOut3471(ρ:A.Env)(q b n T start e W F mx K U r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hr:leP A r mx)(ho:leP A out T)
 (hEnd:leP A (callTimeOut3471 A start K a) T)
 (hf:ClearFrame A P q b n T start (num M 22) (A.succ n) (A.add (A.succ mx) (A.add K a)) mx K U r a B out W):
 ClearFrame A P q b n T (callTimeOut3471 A start K a) (num M 67) (A.succ n) (A.succ mx) mx K U r a B out W:=by
 obtain ⟨h1,h2⟩:=callOutPay3471 A P start K a T hEnd
 have hm:=clearQueryMarker3455 A P mx K U r a B hr
 have h23:=callOutExit3471 A P ρ q b n T start e W F mx K U r a B (A.add K a) out ctx h1 ho
  (fun p hp=>clearMergedData3455 A P mx K U r a B p hr hp) hm hf
 have h67:=actualCoreEntryOut A P ρ q b n T (A.succ (A.add start (A.add K a))) e W F mx K U r a B out ctx h2 ho hm h23
 rw [scEq3005 A P] at h67
 exact h67
include P in
theorem wipeCallHead3471(mx K a:A.α):
 A.add (appendBase3447 A mx K) a=A.add (A.succ mx) (A.add K (A.succ a)):=by
 unfold appendBase3447 queryBase3431
 rw [add_assoc A C,(C).addS,(C).addS,succ_add A C]
def sealCallTime3471(start c K a:A.α):A.α:=
 callTimeOut3471 A (sealWipeTime3463 A start c) K (A.succ a)
include P in
theorem actualSealCall3471(ρ:A.Env)(q b n T start e W F mx K U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (sealCallTime3471 A start c K a) T)
 (hr:leP A r mx)(ho:leP A out T)(hbit:(M).bit a B)
 (hf:AppendFrame A P q b n T start (num M 20) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx K) (A.succ a)) mx K U c r (A.succ a) B A.zero out W):
 ClearFrame A P q b n T (sealCallTime3471 A start c K a) (num M 67) (A.succ n) (A.succ mx) mx K U r (A.succ a) B out W:=by
 have hback:ltP A (A.add (sealWipeTime3463 A start c) (A.add K (A.succ a))) T:=(callOutPay3471 A P _ _ _ _ hEnd).1
 have hpay:leP A (sealWipeTime3463 A start c) T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hback)
 have hw:=sealWipeExit3463 A P ρ q b n T start e W F mx K U c r a B out ctx hpay hr ho hbit hf
 rw [wipeCallHead3471 A P] at hw
 exact actualCallOut3471 A P ρ q b n T _ e W F mx K U r (A.succ a) B out ctx hr ho hEnd hw
#print axioms callOutPay3471
#print axioms actualCallOut3471
#print axioms wipeCallHead3471
#print axioms actualSealCall3471
end ATG.PAResearch.ROOT3471
