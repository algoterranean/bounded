import ScratchBack3465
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
















-- free [j,h0,q,b,n,T,start,mx,K,U,c,a,B,out,W], existential remaining head h.
def scratchMap:TS:=fun i=>match i with
 |0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
 |5=>coeffT3356 18|6=>.succ (.var 5)|7=>.var 0
 |8=>.add (.add (.succ (.succ (.var 8))) (.var 9)) (.var 12)
 |9=>.var 8|10=>.var 9|11=>.var 10|12=>.var 11|13=>.var 11|14=>.var 12
 |15=>.var 13|16=>.zero|17=>.var 14|_=>.var 15
def scratchD:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF scratchMap appendFrameD3447)))
def scratchEnv(h0 q b n T start mx K U c a B out W:A.α):A.Env:=fun j=>match j with
 |0=>h0|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|7=>K|8=>U|9=>c|10=>a|11=>B|12=>out|_=>W
def ScratchCore(j h0 q b n T start mx K U c a B out W:A.α):Prop:=
 ∃h,A.add j h=h0∧AppendFrame A P q b n T (A.add start j) (num M 18) (A.succ n) h (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W
include P in
theorem scratchExact(j h0 q b n T start mx K U c a B out W:A.α):
 feval E (Arithmetic.push j (scratchEnv A h0 q b n T start mx K U c a B out W)) scratchD↔
 (leP A j h0→ScratchCore A P j h0 q b n T start mx K U c a B out W):=by
 unfold scratchD ScratchCore
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push j (scratchEnv A h0 q b n T start mx K U c a B out W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,appendFrameExact3447]
 simp only [scratchMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,appendBase3447,queryBase3431]
 rfl
include P in
theorem scratchAll(ρ:A.Env)(q b n T start e W F mx K U c a B out h0:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start h0) T)(hc:leP A c mx)(hout:leP A out T)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T start (num M 18) (A.succ n) h0 (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 ∀j,leP A j h0→ScratchCore A P j h0 q b n T start mx K U c a B out W:=by
 let η:=scratchEnv A h0 q b n T start mx K U c a B out W
 have hb:feval E (Arithmetic.push A.zero η) scratchD:=
  (scratchExact A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨h0,zero_add A C _,by rw [(C).add0];exact hf⟩)
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) scratchD):feval E (Arithmetic.push (A.succ j) η) scratchD:=by
   apply (scratchExact A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j h0:=(succ_le_lt A C _ _).mp hj
   have hi:ltP A (A.add start j) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hframe⟩:=(scratchExact A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ j (hold.trans hp.symm)
   subst old
   have hh:=scratchBackData A P ρ q b n T (A.add start j) e W F mx K U c a B out p ctx hi hc hout ha hframe
   rw [shiftedSucc2989 A P] at hh
   refine ⟨p,?_,hh⟩;rw [succ_add A C,←(C).addS];exact hold
 intro j hj
 exact (scratchExact A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C scratchD η hb hs j) hj
include P in
theorem scratchExit(ρ:A.Env)(q b n T start e W F mx K U c a B out h0:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start h0) T)(hc:leP A c mx)(hout:leP A out T)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T start (num M 18) (A.succ n) h0 (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (A.succ (A.add start h0)) (num M 19) (A.succ n) (A.succ A.zero) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W:=by
 obtain ⟨old,ho,hframe⟩:=scratchAll A P ρ q b n T start e W F mx K U c a B out h0 ctx (lt_le A _ _ hEnd) hc hout ha hf h0 (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ h0 (ho.trans ((C).add0 _).symm)
 subst old
 have hh:=scratchBackMarker A P ρ q b n T (A.add start h0) e W F mx K U c a B out ctx hEnd hc hout ha hframe
 rw [scEq3005 A P] at hh;exact hh
#print axioms scratchExact
#print axioms scratchAll
#print axioms scratchExit
end ATG.PAResearch.A3465
