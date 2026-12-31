import FirstCount3433
import MetaInduct3433
namespace ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C








def metaTime(start mx:A.α):A.α:=A.succ (A.add (A.succ start) mx)
include P in
theorem firstRoundEntry(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (metaTime A start mx) T)
 (hf:QFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W):
 RoundFrame A P q b n T (metaTime A start mx) (num M 15) (A.succ n) (num M 1) mx n F W:=by
 have hm:ltP A (A.add (A.succ start) mx) T:=(succ_le_lt A C _ _).mp hEnd
 have ht:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hm))
 have hh:=roundEnter A P ρ q b n T start e W F mx ctx ht hf
 rw [scEq3005 A P] at hh
 have h:=metaExit A P ρ q b n T (A.succ start) e W F mx ctx hm hh
 rw [←numOneSucc A P] at h
 exact h

include P in
theorem firstRoundPositive(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (metaTime A start mx) T)
 (hmx:leP A (num M 1) mx)
 (hf:QFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W):
 FirstCountFrame A P q b n T (A.succ (metaTime A start mx)) (num M 16) W mx F:=by
 have hh:=firstCountPositive A P ρ q b n T (metaTime A start mx) e W F mx ctx hEnd hmx
   (firstRoundEntry A P ρ q b n T start e W F mx ctx (lt_le A _ _ hEnd) hf)
 rw [scEq3005 A P] at hh;exact hh

include P in
theorem firstRoundEmpty(ρ:A.Env)(q b n T start e W F:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (metaTime A start A.zero) T)
 (hf:QFrame A P q b n T start (num M 13) (A.succ n) (A.succ A.zero) A.zero n (oneA A) F W):
 RoundFrame A P q b n T (A.succ (metaTime A start A.zero)) q (A.succ n) (num M 1) A.zero n F W:=by
 have hh:=firstCountEmpty A P ρ q b n T (metaTime A start A.zero) e W F ctx hEnd
   (firstRoundEntry A P ρ q b n T start e W F A.zero ctx (lt_le A _ _ hEnd) hf)
 rw [scEq3005 A P] at hh;exact hh
#print axioms firstRoundEntry
#print axioms firstRoundPositive
#print axioms firstRoundEmpty
end ATG.PAResearch.A3441
