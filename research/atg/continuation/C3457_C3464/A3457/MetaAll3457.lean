import MetaStep3457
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

















-- free [j,q,b,n,T,start,mx,K,U,r,out,W] plus remaining h.
def metaOutMap:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 1)
 |5=>coeffT3356 14|6=>.succ (.var 4)|7=>coeffT3356 1|8=>.var 0|9=>.var 7
 |10=>.var 8|11=>.var 9|12=>.zero|13=>.var 10|14=>.var 11|_=>.var 12
def metaOutD:DFormula:=.imp (dle (.var 0) (.var 6))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 7)) (substF metaOutMap countFrameD3439)))
def metaOutEnv(q b n T start mx K U r out W:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>mx|6=>K|7=>U|8=>r|9=>out|_=>W
def MetaOutCore(j q b n T start mx K U r out W:A.α):Prop:=
 ∃h,A.add j h=mx∧CountFrame A P q b n T (A.add start j) (num M 14) (A.succ n) (num M 1) h mx K U A.zero r out W
include P in
theorem metaOutExact(j q b n T start mx K U r out W:A.α):
 feval E (Arithmetic.push j (metaOutEnv A q b n T start mx K U r out W)) metaOutD↔
 (leP A j mx→MetaOutCore A P j q b n T start mx K U r out W):=by
 unfold metaOutD MetaOutCore
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push j (metaOutEnv A q b n T start mx K U r out W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,countFrameExact3439]
 simp only [metaOutMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl

include P in
theorem metaOutAll(ρ:A.Env)(q b n T start e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start mx) T)(hout:leP A out T)
 (hBase:CountFrame A P q b n T start (num M 14) (A.succ n) (num M 1) mx mx K U A.zero r out W):
 ∀j,leP A j mx→MetaOutCore A P j q b n T start mx K U r out W:=by
 let η:=metaOutEnv A q b n T start mx K U r out W
 have hb:feval E (Arithmetic.push A.zero η) metaOutD:=
  (metaOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨mx,zero_add A C _,by rw [(C).add0];exact hBase⟩)
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) metaOutD):feval E (Arithmetic.push (A.succ j) η) metaOutD:=by
   apply (metaOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j mx:=(succ_le_lt A C _ _).mp hj
   have hi:ltP A (A.add start j) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hf⟩:=(metaOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ j (hold.trans hp.symm)
   subst old
   have hm:leP A (A.succ p) mx:=by rw [←hold];exact add_ge_right A C _ _
   have hh:=metaLeftOut A P ρ q b n T (A.add start j) e W F mx K U r out p ctx hi hm hout hf
   rw [shiftedSucc2989 A P] at hh
   refine ⟨p,?_,hh⟩;rw [succ_add A C,←(C).addS];exact hold
 intro j hj
 exact (metaOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C metaOutD η hb hs j) hj

include P in
theorem metaOutExit(ρ:A.Env)(q b n T start e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start mx) T)(hout:leP A out T)
 (hBase:CountFrame A P q b n T start (num M 14) (A.succ n) (num M 1) mx mx K U A.zero r out W):
 CountFrame A P q b n T (A.succ (A.add start mx)) (num M 15) (A.succ n) (num M 1) (num M 1) mx K U A.zero r out W:=by
 obtain ⟨old,ho,hf⟩:=metaOutAll A P ρ q b n T start e W F mx K U r out ctx (lt_le A _ _ hEnd) hout hBase mx (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ mx (ho.trans ((C).add0 _).symm)
 subst old
 have hh:=metaMarkerOut A P ρ q b n T (A.add start mx) e W F mx K U r out ctx hEnd hout hf
 rw [scEq3005 A P] at hh;exact hh
#print axioms metaOutExact
#print axioms metaOutAll
#print axioms metaOutExit
end ATG.PAResearch.A3457
