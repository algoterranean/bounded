import WalkStep3457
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
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C


















-- free [j,d,q,b,n,T,start,mx,K,U,c,out,W].
def walkMap:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 0)
 |5=>coeffT3356 16|6=>.succ (.var 4)|7=>.succ (.var 10)|8=>.add (.succ (.var 10)) (.var 0)
 |9=>.var 7|10=>.var 8|11=>.var 9|12=>.var 10|13=>.var 10|14=>.var 11|_=>.var 12
def walkD:DFormula:=.imp (dle (.var 0) (.var 1)) (substF walkMap countFrameD3439)
def walkEnv(d q b n T start mx K U c out W:A.α):A.Env:=fun j=>match j with
 |0=>d|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|7=>K|8=>U|9=>c|10=>out|_=>W
def WalkCore(j q b n T start mx K U c out W:A.α):Prop:=
 CountFrame A P q b n T (A.add start j) (num M 16) (A.succ n) (A.succ c) (A.add (A.succ c) j) mx K U c c out W
include P in
theorem walkOutExact(j d q b n T start mx K U c out W:A.α):
 feval E (Arithmetic.push j (walkEnv A d q b n T start mx K U c out W)) walkD↔
 (leP A j d→WalkCore A P j q b n T start mx K U c out W):=by
 unfold walkD WalkCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,countFrameExact3439]
 simp only [walkMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem walkOutAll(ρ:A.Env)(q b n T start e W F mx K U c out d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start d) T)(hout:leP A out T)
 (hgap:A.add (A.succ c) d=A.succ mx)
 (hf:CountFrame A P q b n T start (num M 16) (A.succ n) (A.succ c) (A.succ c) mx K U c c out W):
 ∀j,leP A j d→WalkCore A P j q b n T start mx K U c out W:=by
 let η:=walkEnv A d q b n T start mx K U c out W
 have hb:feval E (Arithmetic.push A.zero η) walkD:=by
   apply (walkOutExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro _;unfold WalkCore;rw [(C).add0,(C).add0];exact hf
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) walkD):feval E (Arithmetic.push (A.succ j) η) walkD:=by
   apply (walkOutExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j d:=(succ_le_lt A C _ _).mp hj
   have hi:ltP A (A.add start j) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hle:leP A (A.add (A.succ c) j) mx:=(lt_succ_le A C _ _).mp (hgap ▸ add_lt_mono_left A C _ _ _ hlt)
   have hgt:ltP A c (A.add (A.succ c) j):=lt_le_trans A C _ _ _ (lt_self_succ A C _) (add_ge_left A _ _)
   have hh:=queryWalkData A P ρ q b n T (A.add start j) e W F mx K U c out (A.add (A.succ c) j) ctx hi hout hgt hle
    ((walkOutExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [shiftedSucc2989 A P,←(C).addS] at hh;exact hh
 intro j hj
 exact (walkOutExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C walkD η hb hs j) hj
include P in
theorem walkOutExit(ρ:A.Env)(q b n T start e W F mx K U c out d:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start d) T)(hout:leP A out T)
 (hc:leP A c mx)(hgap:A.add (A.succ c) d=A.succ mx)
 (hf:CountFrame A P q b n T start (num M 16) (A.succ n) (A.succ c) (A.succ c) mx K U c c out W):
 CountFrame A P q b n T (A.succ (A.add start d)) (num M 17) (A.succ n) (A.succ c) (queryBase3431 A mx) mx K U c c out W:=by
 have hh:=walkOutAll A P ρ q b n T start e W F mx K U c out d ctx (lt_le A _ _ hEnd) hout hgap hf d (le_refl A C _)
 unfold WalkCore at hh;rw [hgap] at hh
 have h:=queryWalkMarker A P ρ q b n T (A.add start d) e W F mx K U c out ctx hEnd hout hc hh
 rw [scEq3005 A P] at h;exact h

-- same environment, but count K arbitrary original-plus-prefix query bits.
def endMap:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 0)
 |5=>coeffT3356 17|6=>.succ (.var 4)|7=>.succ (.var 10)|8=>.add (.succ (.succ (.var 7))) (.var 0)
 |9=>.var 7|10=>.var 8|11=>.var 9|12=>.var 10|13=>.var 10|14=>.var 11|_=>.var 12
def endD:DFormula:=.imp (dle (.var 0) (.var 1)) (substF endMap countFrameD3439)
def EndCore(j q b n T start mx K U c out W:A.α):Prop:=
 CountFrame A P q b n T (A.add start j) (num M 17) (A.succ n) (A.succ c) (A.add (queryBase3431 A mx) j) mx K U c c out W
include P in
theorem endOutExact(j K q b n T start mx U c out W:A.α):
 feval E (Arithmetic.push j (walkEnv A K q b n T start mx K U c out W)) endD↔
 (leP A j K→EndCore A P j q b n T start mx K U c out W):=by
 unfold endD EndCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,countFrameExact3439]
 simp only [endMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,queryBase3431]
 rfl
include P in
theorem endOutAll(ρ:A.Env)(q b n T start e W F mx K U c out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start K) T)(hout:leP A out T)(hc:leP A c mx)
 (hf:CountFrame A P q b n T start (num M 17) (A.succ n) (A.succ c) (queryBase3431 A mx) mx K U c c out W):
 ∀j,leP A j K→EndCore A P j q b n T start mx K U c out W:=by
 let η:=walkEnv A K q b n T start mx K U c out W
 have hb:feval E (Arithmetic.push A.zero η) endD:=by
   apply (endOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro _;unfold EndCore;rw [(C).add0,(C).add0];exact hf
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) endD):feval E (Arithmetic.push (A.succ j) η) endD:=by
   apply (endOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j K:=(succ_le_lt A C _ _).mp hj
   have hi:ltP A (A.add start j) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hh:=queryEndData A P ρ q b n T (A.add start j) e W F mx K U c out j ctx hi hout hc hlt
    ((endOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [shiftedSucc2989 A P] at hh;exact hh
 intro j hj
 exact (endOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C endD η hb hs j) hj
include P in
theorem endOutExit(ρ:A.Env)(q b n T start e W F mx K U c out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start K) T)(hout:leP A out T)(hc:leP A c mx)
 (hf:CountFrame A P q b n T start (num M 17) (A.succ n) (A.succ c) (queryBase3431 A mx) mx K U c c out W):
 CountFrame A P q b n T (A.succ (A.add start K)) (num M 28) (A.succ n) (A.succ c) (A.add (queryBase3431 A mx) K) mx K U c c out W:=by
 have hh:=endOutAll A P ρ q b n T start e W F mx K U c out ctx (lt_le A _ _ hEnd) hout hc hf K (le_refl A C _)
 have h:=queryEndMarker A P ρ q b n T (A.add start K) e W F mx K U c out ctx hEnd hout hc hh
 rw [scEq3005 A P] at h;exact h

#print axioms walkOutExact
#print axioms walkOutAll
#print axioms walkOutExit
#print axioms endOutExact
#print axioms endOutAll
#print axioms endOutExit
end ATG.PAResearch.A3457
