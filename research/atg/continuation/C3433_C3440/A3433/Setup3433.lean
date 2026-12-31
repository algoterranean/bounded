import QBackInduct3425
import CopyInduct3425
import QueryRead3431
import QuerySyntax3431
namespace ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3423 ATG.PAResearch.A3385
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C






def backTime(start n:A.α):A.α:=A.succ (A.add start (A.succ n))
def copyTime(start n:A.α):A.α:=A.succ (A.add (backTime A start n) n)
def setupTime(start n:A.α):A.α:=A.succ (A.add (copyTime A start n) n)
include P in
theorem setupPay(start n T:A.α)(hb:leP A (setupTime A start n) T):
 ltP A (A.add start (sc M n)) T∧ltP A (A.add (backTime A start n) n) T∧ltP A (A.add (copyTime A start n) n) T:=by
 have h3:ltP A (A.add (copyTime A start n) n) T:=(succ_le_lt A C _ _).mp hb
 have h2:ltP A (A.add (backTime A start n) n) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3))
 have h1:ltP A (A.add start (A.succ n)) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2))
 rw [scEq3005 A P];exact ⟨h1,h2,h3⟩
include P in
theorem setupQuery(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hb:leP A (setupTime A start n) T)
 (hRead:∀p,ltP A p n→QV A P mx n (oneA A) F (num M 1) (A.add (queryBase3431 A mx) p)=A.zero∨QV A P mx n (oneA A) F (num M 1) (A.add (queryBase3431 A mx) p)=num M 1)
 (hMarker:QV A P mx n (oneA A) F (num M 1) (A.succ mx)=num M 2)
 (hBase:MarkedWidthFrame A P q b n T start (sc M n) mx W):
 QFrame A P q b n T (setupTime A start n) (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W:=by
 obtain ⟨h1,h2,h3⟩:=setupPay A P start n T hb
 have ha:=inputBackExit A P ρ q b n T start e W F mx ctx h1 hBase
 rw [scEq3005 A P] at ha
 have hc:=copyExit A P ρ q b n T (backTime A start n) e W F mx ctx h2 ha
 exact qBackExit A P ρ q b n T (copyTime A start n) e W F mx ctx h3 hRead hMarker hc

include P in
theorem actualSetupQuery(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hb:leP A (setupTime A start n) T)
 (hBase:MarkedWidthFrame A P q b n T start (sc M n) mx W):
 QFrame A P q b n T (setupTime A start n) (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W:=by
 apply setupQuery A P ρ q b n T start e W F mx ctx hb _ (queryLeftMarker3431 A P mx n F (oneA A)) hBase
 intro i hi
 rw [queryPayload3431 A P mx n F i (oneA A) hi]
 split_ifs <;> simp


include P in
theorem setupMono(s t n:A.α)(h:leP A s t):leP A (setupTime A s n) (setupTime A t n):=by
 have h1:=add_mono_left A C s t (A.succ n) h
 rw [add_comm A C (A.succ n) s,add_comm A C (A.succ n) t] at h1
 have h2:leP A (backTime A s n) (backTime A t n):=succMono A P _ _ h1
 have h3:=add_mono_left A C _ _ n h2
 rw [add_comm A C n (backTime A s n),add_comm A C n (backTime A t n)] at h3
 have h4:leP A (copyTime A s n) (copyTime A t n):=succMono A P _ _ h3
 have h5:=add_mono_left A C _ _ n h4
 rw [add_comm A C n (copyTime A s n),add_comm A C n (copyTime A t n)] at h5
 exact succMono A P _ _ h5
include P in
theorem compiledSetupQuery(q b e R:A.α)
 (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
 ∃b' e',∀m F,(M).length F=sc M (A.mul m (num M 3))→(M).bit (A.mul m (num M 3)) F→
 let n:=A.mul m (num M 3)
 let B:=paidRow A (A.succ m) (tokenBudget A m)
 let T:=setupTime A B n
 ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F∧
 leP A row T∧leP A mx m∧MaxRun A (RawStroke3423 A P F) m mx∧
 QFrame A P (wrapQ A P q) b' n T row (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W:=by
 obtain ⟨b',e',hgen⟩:=compiledWidthCtx A P q b e R hs
 refine ⟨b',e',fun m F hlen hbit=>?_⟩
 let n:=A.mul m (num M 3)
 let B:=paidRow A (A.succ m) (tokenBudget A m)
 let T:=setupTime A B n
 obtain ⟨W,hctx⟩:=hgen n T F hlen hbit
 have hback:leP A B (backTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hcopy:leP A (backTime A B n) (copyTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hlast:leP A (copyTime A B n) T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hT:leP A B T:=le_trans A C _ _ _ hback (le_trans A C _ _ _ hcopy hlast)
 obtain ⟨row,mx,hpay,hmx,hMax,hf⟩:=semanticFullWidth A P (wrapParams A P q b e R) m (wrapQ A P q) b' n T e' W F hctx rfl rfl hT
 have hp:leP A (setupTime A row n) T:=setupMono A P row B n hpay
 exact ⟨W,setupTime A row n,mx,hctx,hp,hmx,hMax,actualSetupQuery A P _ _ _ _ _ _ _ _ _ _ hctx hp hf⟩

#print axioms setupPay
#print axioms setupQuery
#print axioms actualSetupQuery
#print axioms setupMono
#print axioms compiledSetupQuery
end ATG.PAResearch.A3433
