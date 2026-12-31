import CountAll3457
namespace ATG.PAResearch.A3457
open ATG.PAResearch.A3449
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C



















def roundCountStart(start mx:A.α):A.α:=A.succ (A.add (A.succ start) mx)
def nextRoundTime(start mx r:A.α):A.α:=A.succ (A.add (roundCountStart A start mx) r)
include P in
theorem roundCountPay(start mx r T:A.α)(h:leP A (nextRoundTime A start mx r) T):
 ltP A start T∧ltP A (A.add (A.succ start) mx) T∧ltP A (A.add (roundCountStart A start mx) r) T:=by
 have h3:ltP A (A.add (roundCountStart A start mx) r) T:=(succ_le_lt A C _ _).mp h
 have h2:ltP A (A.add (A.succ start) mx) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3))
 have h1:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2))
 exact ⟨h1,h2,h3⟩
include P in
theorem roundCountEntry(ρ:A.Env)(q b n T start e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(h:leP A (roundCountStart A start mx) T)(hr:leP A r mx)(hout:leP A out T)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U r out W):
 CountFrame A P q b n T (roundCountStart A start mx) (num M 15) (A.succ n) (num M 1) (num M 1) mx K U A.zero r out W:=by
 have h2:ltP A (A.add (A.succ start) mx) T:=(succ_le_lt A C _ _).mp h
 have h1:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2))
 have h14:=roundEnterOut A P ρ q b n T start e W F mx K U r out ctx h1 hr hout hf
 rw [scEq3005 A P] at h14
 exact metaOutExit A P ρ q b n T (A.succ start) e W F mx K U r out ctx h2 hout h14
include P in
theorem nextRoundPositive(ρ:A.Env)(q b n T start e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(h:leP A (nextRoundTime A start mx r) T)(hr:ltP A r mx)(hout:leP A out T)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U r out W):
 CountFrame A P q b n T (nextRoundTime A start mx r) (num M 16) (A.succ n) (A.succ (A.succ r)) (A.succ (A.succ r)) mx K U (A.succ r) (A.succ r) out W:=by
 obtain ⟨_,_,h3⟩:=roundCountPay A P start mx r T h
 have hp:leP A (roundCountStart A start mx) T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3)
 exact countOutNext A P ρ q b n T (roundCountStart A start mx) e W F mx K U r out ctx h3 hout hr
  (roundCountEntry A P ρ q b n T start e W F mx K U r out ctx hp (lt_le A _ _ hr) hout hf)
include P in
theorem nextRoundTerminal(ρ:A.Env)(q b n T start e W F mx K U out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(h:leP A (nextRoundTime A start mx mx) T)(hout:leP A out T)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U mx out W):
 CountFrame A P q b n T (nextRoundTime A start mx mx) q (A.succ n) (A.succ mx) (A.succ mx) mx K U mx mx out W:=by
 obtain ⟨_,_,h3⟩:=roundCountPay A P start mx mx T h
 have hp:leP A (roundCountStart A start mx) T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3)
 exact countOutEnd A P ρ q b n T (roundCountStart A start mx) e W F mx K U out ctx h3 hout
  (roundCountEntry A P ρ q b n T start e W F mx K U mx out ctx hp (le_refl A C _) hout hf)
#print axioms roundCountPay
#print axioms roundCountEntry
#print axioms nextRoundPositive
#print axioms nextRoundTerminal
end ATG.PAResearch.A3457
