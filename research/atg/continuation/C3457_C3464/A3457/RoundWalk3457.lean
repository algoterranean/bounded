import RoundCount3457
import WalkAll3457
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




















def roundWalkStart(start mx r d:A.α):A.α:=A.succ (A.add (nextRoundTime A start mx r) d)
def roundPutTime(start mx r d K:A.α):A.α:=A.succ (A.add (roundWalkStart A start mx r d) K)
include P in
theorem roundPutPay(start mx r d K T:A.α)(h:leP A (roundPutTime A start mx r d K) T):
 leP A (nextRoundTime A start mx r) T∧ltP A (A.add (nextRoundTime A start mx r) d) T∧ltP A (A.add (roundWalkStart A start mx r d) K) T:=by
 have h3:ltP A (A.add (roundWalkStart A start mx r d) K) T:=(succ_le_lt A C _ _).mp h
 have h2:ltP A (A.add (nextRoundTime A start mx r) d) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3))
 exact ⟨le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2),h2,h3⟩
include P in
theorem nextRoundPut(ρ:A.Env)(q b n T start e W F mx K U r out d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(h:leP A (roundPutTime A start mx r d K) T)(hr:ltP A r mx)(hout:leP A out T)
 (hgap:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U r out W):
 CountFrame A P q b n T (roundPutTime A start mx r d K) (num M 28) (A.succ n) (A.succ (A.succ r)) (A.add (queryBase3431 A mx) K) mx K U (A.succ r) (A.succ r) out W:=by
 obtain ⟨h1,h2,h3⟩:=roundPutPay A P start mx r d K T h
 have h16:=nextRoundPositive A P ρ q b n T start e W F mx K U r out ctx h1 hr hout hf
 have hc:leP A (A.succ r) mx:=(succ_le_lt A C _ _).mpr hr
 have h17:=walkOutExit A P ρ q b n T (nextRoundTime A start mx r) e W F mx K U (A.succ r) out d ctx h2 hout hc hgap h16
 exact endOutExit A P ρ q b n T (roundWalkStart A start mx r d) e W F mx K U (A.succ r) out ctx h3 hout hc h17
#print axioms roundPutPay
#print axioms nextRoundPut
end ATG.PAResearch.A3457
