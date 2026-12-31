import ToEndInduct3441
import ToQueryInduct3441
import FirstRound3441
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











def countTime(start mx:A.α):A.α:=A.succ (metaTime A start mx)
def walkTime(start mx d:A.α):A.α:=A.succ (A.add (countTime A start mx) d)
def putTime(start mx d n:A.α):A.α:=A.succ (A.add (walkTime A start mx d) n)

include P in
theorem positiveWidthGap(mx:A.α)(hm:leP A (num M 1) mx):∃d,A.add (num M 2) d=A.succ mx:=by
 obtain ⟨d,hd⟩:=hm
 exact ⟨d,by rw [numTwoSucc A P,succ_add A C,hd]⟩

include P in
theorem firstWalkPay(start mx d n T:A.α)(hEnd:leP A (putTime A start mx d n) T):
 ltP A (metaTime A start mx) T∧ltP A (A.add (countTime A start mx) d) T∧ltP A (A.add (walkTime A start mx d) n) T:=by
 have h3:ltP A (A.add (walkTime A start mx d) n) T:=(succ_le_lt A C _ _).mp hEnd
 have h2:ltP A (A.add (countTime A start mx) d) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3))
 have h1:ltP A (metaTime A start mx) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2))
 exact ⟨h1,h2,h3⟩

include P in
theorem firstWalk(ρ:A.Env)(q b n T start e W F mx d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (putTime A start mx d n) T)
 (hmx:leP A (num M 1) mx)(hgap:A.add (num M 2) d=A.succ mx)
 (hf:QFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W):
 CountFrame A P q b n T (putTime A start mx d n) (num M 28) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) n) mx n F (num M 1) (num M 1) A.zero W:=by
 obtain ⟨h1,h2,h3⟩:=firstWalkPay A P start mx d n T hEnd
 have hh:=firstRoundPositive A P ρ q b n T start e W F mx ctx h1 hmx hf
 have hc:=firstCountAsFrame A P q b n T (countTime A start mx) W mx F hh
 have hq:=toQueryExit A P ρ q b n T (countTime A start mx) e W F mx d ctx h2 hgap hmx hc
 exact toEndExit A P ρ q b n T (walkTime A start mx d) e W F mx ctx h3 hmx hq

#print axioms positiveWidthGap
#print axioms firstWalkPay
#print axioms firstWalk
end ATG.PAResearch.A3441
