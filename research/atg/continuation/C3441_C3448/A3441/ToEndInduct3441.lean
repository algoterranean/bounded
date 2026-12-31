import ToEnd3441
import CountSyntax3439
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










-- free [k,q,b,n,T,start,mx,F,W]
def toEndMap:TS:=fun j=>match j with
 |0=>.var 1|1=>.var 2|2=>.var 3|3=>.var 4|4=>.add (.var 5) (.var 0)
 |5=>coeffT3356 17|6=>.succ (.var 3)|7=>coeffT3356 2|8=>.add (.succ (.succ (.var 6))) (.var 0)
 |9=>.var 6|10=>.var 3|11=>.var 7|12=>coeffT3356 1|13=>coeffT3356 1|14=>.zero|_=>.var 8
def toEndD:DFormula:=.imp (dle (.var 0) (.var 3)) (substF toEndMap countFrameD3439)
def toEndEnv(q b n T start mx F W:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>mx|6=>F|_=>W
def ToEndCore(k q b n T start mx F W:A.α):Prop:=
 CountFrame A P q b n T (A.add start k) (num M 17) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) k) mx n F (num M 1) (num M 1) A.zero W
include P in
theorem toEndExact(k q b n T start mx F W:A.α):
 feval E (Arithmetic.push k (toEndEnv A q b n T start mx F W)) toEndD↔(leP A k n→ToEndCore A P k q b n T start mx F W):=by
 unfold toEndD ToEndCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,countFrameExact3439]
 simp only [toEndMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,queryBase3431]
 rfl
include P in
theorem toEndAll(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start n) T)(hmx:leP A (num M 1) mx)
 (hBase:CountFrame A P q b n T start (num M 17) (A.succ n) (num M 2) (queryBase3431 A mx) mx n F (num M 1) (num M 1) A.zero W):
 ∀k,leP A k n→ToEndCore A P k q b n T start mx F W:=by
 let η:=toEndEnv A q b n T start mx F W
 have hb:feval E (Arithmetic.push A.zero η) toEndD:=by
   apply (toEndExact A P _ _ _ _ _ _ _ _ _).mpr;intro _;unfold ToEndCore;rw [(C).add0,(C).add0];exact hBase
 have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) toEndD):feval E (Arithmetic.push (A.succ k) η) toEndD:=by
   apply (toEndExact A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k n:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hh:=toEndData A P ρ q b n T (A.add start k) e W F mx k ctx hi hmx hlt
    ((toEndExact A P _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [shiftedSucc2989 A P] at hh
   exact hh
 intro k hk
 exact (toEndExact A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C toEndD η hb hs k) hk
include P in
theorem toEndExit(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start n) T)(hmx:leP A (num M 1) mx)
 (hBase:CountFrame A P q b n T start (num M 17) (A.succ n) (num M 2) (queryBase3431 A mx) mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (A.succ (A.add start n)) (num M 28) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) n) mx n F (num M 1) (num M 1) A.zero W:=by
 have hh:=toEndAll A P ρ q b n T start e W F mx ctx (lt_le A _ _ hEnd) hmx hBase n (le_refl A C _)
 have hr:=toEndMarker A P ρ q b n T (A.add start n) e W F mx ctx hEnd hmx hh
 rw [scEq3005 A P] at hr;exact hr
#print axioms toEndExact
#print axioms toEndAll
#print axioms toEndExit
end ATG.PAResearch.A3441
