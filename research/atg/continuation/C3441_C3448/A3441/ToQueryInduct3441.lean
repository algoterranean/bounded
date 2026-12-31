import ToQuery3441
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









-- free [k,d,q,b,n,T,start,mx,F,W]
def toQueryMap:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 0)
 |5=>coeffT3356 16|6=>.succ (.var 4)|7=>coeffT3356 2|8=>.add (coeffT3356 2) (.var 0)
 |9=>.var 7|10=>.var 4|11=>.var 8|12=>coeffT3356 1|13=>coeffT3356 1|14=>.zero|_=>.var 9
def toQueryD:DFormula:=.imp (dle (.var 0) (.var 1)) (substF toQueryMap countFrameD3439)
def toQueryEnv(d q b n T start mx F W:A.α):A.Env:=fun j=>match j with
 |0=>d|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|7=>F|_=>W
def ToQueryCore(k q b n T start mx F W:A.α):Prop:=
 CountFrame A P q b n T (A.add start k) (num M 16) (A.succ n) (num M 2) (A.add (num M 2) k) mx n F (num M 1) (num M 1) A.zero W
include P in
theorem toQueryExact(k d q b n T start mx F W:A.α):
 feval E (Arithmetic.push k (toQueryEnv A d q b n T start mx F W)) toQueryD↔(leP A k d→ToQueryCore A P k q b n T start mx F W):=by
 unfold toQueryD ToQueryCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,countFrameExact3439]
 simp only [toQueryMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem toQueryAll(ρ:A.Env)(q b n T start e W F mx d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start d) T)
 (hgap:A.add (num M 2) d=A.succ mx)
 (hBase:CountFrame A P q b n T start (num M 16) (A.succ n) (num M 2) (num M 2) mx n F (num M 1) (num M 1) A.zero W):
 ∀k,leP A k d→ToQueryCore A P k q b n T start mx F W:=by
 let η:=toQueryEnv A d q b n T start mx F W
 have hb:feval E (Arithmetic.push A.zero η) toQueryD:=by
   apply (toQueryExact A P _ _ _ _ _ _ _ _ _ _).mpr;intro _;unfold ToQueryCore;rw [(C).add0,(C).add0];exact hBase
 have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) toQueryD):feval E (Arithmetic.push (A.succ k) η) toQueryD:=by
   apply (toQueryExact A P _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k d:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hle:leP A (A.add (num M 2) k) mx:=(lt_succ_le A C _ _).mp (hgap ▸ add_lt_mono_left A C _ _ _ hlt)
   have hgt:ltP A (num M 1) (A.add (num M 2) k):=lt_le_trans A C _ _ _ (numeralLt A P 1 2 (by decide)) (add_ge_left A _ _)
   have hh:=toQueryData A P ρ q b n T (A.add start k) e W F mx (A.add (num M 2) k) ctx hi hgt hle
    ((toQueryExact A P _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [shiftedSucc2989 A P,←(C).addS] at hh
   exact hh
 intro k hk
 exact (toQueryExact A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C toQueryD η hb hs k) hk
include P in
theorem toQueryExit(ρ:A.Env)(q b n T start e W F mx d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start d) T)
 (hgap:A.add (num M 2) d=A.succ mx)(hm:leP A (num M 1) mx)
 (hBase:CountFrame A P q b n T start (num M 16) (A.succ n) (num M 2) (num M 2) mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (A.succ (A.add start d)) (num M 17) (A.succ n) (num M 2) (A.succ (A.succ mx)) mx n F (num M 1) (num M 1) A.zero W:=by
 have hh:=toQueryAll A P ρ q b n T start e W F mx d ctx (lt_le A _ _ hEnd) hgap hBase d (le_refl A C _)
 unfold ToQueryCore at hh;rw [hgap] at hh
 have hr:=toQueryMarker A P ρ q b n T (A.add start d) e W F mx ctx hEnd hm hh
 rw [scEq3005 A P] at hr;exact hr
#print axioms toQueryExact
#print axioms toQueryAll
#print axioms toQueryExit
end ATG.PAResearch.A3441
