import UnitAppend3465
import ActualCallOut3471
import RoundWalk3457
namespace ATG.PAResearch.A3465
open ATG.PAResearch.A3457
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471 ATG.PAResearch.ROOT3455
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
















noncomputable def unitCallTime(start v K:A.α):A.α:=
 sealCallTime3471 A (unitAppendTime A P start (A.succ v)) (A.succ v) K (A.add (strokeOffset A P (A.succ v)) (num M 5))

include P in
theorem unitCallPay(start v K T:A.α)(h:leP A (unitCallTime A P start v K) T):
 leP A (unitAppendTime A P start (A.succ v)) T:=by
 let x:=unitAppendTime A P start (A.succ v)
 let c:=A.succ v
 let a:=A.add (strokeOffset A P c) (num M 5)
 have hback:ltP A (A.add (sealWipeTime3463 A x c) (A.add K (A.succ a))) T:=(callOutPay3471 A P _ _ _ _ h).1
 have hw:leP A (sealWipeTime3463 A x c) T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hback)
 have hx:leP A x (sealWipeTime3463 A x c):=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
 exact le_trans A C _ _ _ hx hw
include P in
theorem actualUnitCall(ρ:A.Env)(q b n T start e W F mx K U v out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A (A.succ v) mx)(hout:leP A out T)
 (hEnd:leP A (unitCallTime A P start v K) T)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (A.succ (A.succ v)) (appendBase3447 A mx K) mx K U (A.succ v) (A.succ v) out W):
 ∃B,UnitWord3459 A P v A.zero B∧ClearFrame A P q b n T (unitCallTime A P start v K) (num M 67) (A.succ n) (A.succ mx) mx K U (A.succ v) (unitLength3459 A P v) B out W:=by
 obtain ⟨B,hB,h20⟩:=markedUnitAppend A P ρ q b n T start e W F mx K U v out ctx hc hout (unitCallPay A P start v K T hEnd) hf
 rw [unitLengthSucc A P v] at h20
 have hh:=actualSealCall3471 A P ρ q b n T (unitAppendTime A P start (A.succ v)) e W F mx K U (A.succ v) (A.succ v) (A.add (strokeOffset A P (A.succ v)) (num M 5)) B out ctx hEnd hc hout (unitLastBit A P v B hB) h20
 exact ⟨B,hB,by rw [unitLengthSucc A P v];exact hh⟩

noncomputable def roundUnitCallTime(start mx v d K:A.α):A.α:=
 unitCallTime A P (roundPutTime A start mx v d K) v K
include P in
theorem roundUnitCallPay(start mx v d K T:A.α)(h:leP A (roundUnitCallTime A P start mx v d K) T):
 leP A (roundPutTime A start mx v d K) T:=by
 let s:=roundPutTime A start mx v d K
 let c:=A.succ v
 have h1:leP A s (unitOpenTime A P s):=add_ge_left A _ _
 have h2:leP A (unitOpenTime A P s) (unitStrokeStart A P s c):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have h3:leP A (unitStrokeStart A P s c) (unitStrokeEnd A P s c):=add_ge_left A _ _
 have h4:leP A (unitStrokeEnd A P s c) (unitSuffixStart A P s c):=lt_le A _ _ (lt_self_succ A C _)
 have h5:leP A (unitSuffixStart A P s c) (unitAppendTime A P s c):=add_ge_left A _ _
 exact le_trans A C _ _ _ h1 (le_trans A C _ _ _ h2 (le_trans A C _ _ _ h3 (le_trans A C _ _ _ h4 (le_trans A C _ _ _ h5 (unitCallPay A P s v K T h)))))
include P in
theorem actualRoundUnitCall(ρ:A.Env)(q b n T start e W F mx K U v out d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hv:ltP A v mx)(hout:leP A out T)
 (hgap:A.add (A.succ (A.succ v)) d=A.succ mx)
 (hEnd:leP A (roundUnitCallTime A P start mx v d K) T)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U v out W):
 ∃B,UnitWord3459 A P v A.zero B∧ClearFrame A P q b n T (roundUnitCallTime A P start mx v d K) (num M 67) (A.succ n) (A.succ mx) mx K U (A.succ v) (unitLength3459 A P v) B out W:=by
 have h28:=nextRoundPut A P ρ q b n T start e W F mx K U v out d ctx (roundUnitCallPay A P start mx v d K T hEnd) hv hout hgap hf
 exact actualUnitCall A P ρ q b n T (roundPutTime A start mx v d K) e W F mx K U v out ctx ((succ_le_lt A C _ _).mpr hv) hout hEnd h28
#print axioms unitCallPay
#print axioms actualUnitCall
#print axioms roundUnitCallPay
#print axioms actualRoundUnitCall
end ATG.PAResearch.A3465
