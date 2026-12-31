import CopyStep3425
import InputInduct3425
import QuerySyntax3431
namespace ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431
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
def copyMap:TS:=fun j=>match j with
 |0=>.var 1|1=>.var 2|2=>.var 3|3=>.var 4|4=>.add (.var 5) (.var 0)
 |5=>coeffT3356 11|6=>.succ (.var 0)|7=>.add (.succ (.succ (.var 6))) (.var 0)
 |8=>.var 6|9=>.var 0|10=>.zero|11=>.var 7|_=>.var 8
def copyD:DFormula:=.imp (dle (.var 0) (.var 3)) (substF copyMap queryFrameD3431)
def copyEnv(q b n T start mx F W:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>mx|6=>F|_=>W
def CopyCore(k q b n T start mx F W:A.α):Prop:=
 QFrame A P q b n T (A.add start k) (num M 11) (A.succ k) (A.add (queryBase3431 A mx) k) mx k A.zero F W
include P in
theorem copyExact(k q b n T start mx F W:A.α):
 feval E (Arithmetic.push k (copyEnv A q b n T start mx F W)) copyD↔
 (leP A k n→CopyCore A P k q b n T start mx F W):=by
 unfold copyD CopyCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,queryFrameExact3431]
 simp only [copyMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,queryBase3431]
 rfl
include P in
theorem copyAll(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start n) T)
 (hBase:BlankQueryFrame A P q b n T start (num M 11) (A.succ A.zero) mx W):
 ∀k,leP A k n→CopyCore A P k q b n T start mx F W:=by
 let η:=copyEnv A q b n T start mx F W
 have hv:QV A P mx A.zero A.zero F=markedV A P mx:=by funext j p;exact queryZero A P mx F j p
 have hb:feval E (Arithmetic.push A.zero η) copyD:=by
   apply (copyExact A P _ _ _ _ _ _ _ _ _).mpr;intro _
   unfold CopyCore QFrame
   rw [(C).add0,(C).add0,hv]
   exact hBase
 have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) copyD):feval E (Arithmetic.push (A.succ k) η) copyD:=by
   apply (copyExact A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k n:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hh:=copyOne A P ρ q b n T (A.add start k) e W F mx k ctx hi hlt
     ((copyExact A P _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [shiftedSucc2989 A P] at hh
   exact hh
 intro k hk
 exact (copyExact A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C copyD η hb hs k) hk
include P in
theorem copyExit(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start n) T)
 (hBase:BlankQueryFrame A P q b n T start (num M 11) (A.succ A.zero) mx W):
 QFrame A P q b n T (A.succ (A.add start n)) (num M 12) (A.succ n) (A.add (A.succ mx) n) mx n (oneA A) F W:=by
 have hh:=copySeal A P ρ q b n T (A.add start n) e W F mx ctx hEnd
  (copyAll A P ρ q b n T start e W F mx ctx (lt_le A _ _ hEnd) hBase n (le_refl A C _))
 rw [scEq3005 A P] at hh
 exact hh
#print axioms copyExact
#print axioms copyAll
#print axioms copyExit
end ATG.PAResearch.A3425
