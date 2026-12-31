import CallBackOut3457
import ClearSyntax3455
import ClearRead3455
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356 ATG.PAResearch.A3457
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open Arithmetic (feval teval)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- free [i,L,q,b,n,T,start,mx,K,U,r,a,B,out,W], existential remaining h.
def callOutMap3471:TS:=fun j=>match j with
 |0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
 |5=>coeffT3356 22|6=>.succ (.var 5)|7=>.add (.succ (.var 8)) (.var 0)
 |8=>.var 8|9=>.var 9|10=>.var 10|11=>.var 11|12=>.var 12|13=>.var 13|14=>.var 14|_=>.var 15
def callOutD3471:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF callOutMap3471 clearFrameD3455)))
def callOutEnv3471(L q b n T start mx K U r a B out W:A.α):A.Env:=fun j=>match j with
 |0=>L|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|7=>K|8=>U|9=>r|10=>a|11=>B|12=>out|_=>W
def CallCoreOut3471(i L q b n T start mx K U r a B out W:A.α):Prop:=
 ∃h,A.add i h=L∧ClearFrame A P q b n T (A.add start i) (num M 22) (A.succ n) (A.add (A.succ mx) h) mx K U r a B out W
include P in
theorem callOutExact3471(i L q b n T start mx K U r a B out W:A.α):
 feval E (Arithmetic.push i (callOutEnv3471 A L q b n T start mx K U r a B out W)) callOutD3471↔
 (leP A i L→CallCoreOut3471 A P i L q b n T start mx K U r a B out W):=by
 unfold callOutD3471 CallCoreOut3471
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push i (callOutEnv3471 A L q b n T start mx K U r a B out W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,clearFrameExact3455]
 simp only [callOutMap3471,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem callOutAll3471(ρ:A.Env)(q b n T start e W F mx K U r a B L out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start L) T)(ho:leP A out T)
 (hRead:∀p,ltP A p L→ClearV A P mx K U r a B (num M 1) (A.add (queryBase3431 A mx) p)=A.zero∨ClearV A P mx K U r a B (num M 1) (A.add (queryBase3431 A mx) p)=num M 1)
 (hBase:ClearFrame A P q b n T start (num M 22) (A.succ n) (A.add (A.succ mx) L) mx K U r a B out W):
 ∀i,leP A i L→CallCoreOut3471 A P i L q b n T start mx K U r a B out W:=by
 let η:=callOutEnv3471 A L q b n T start mx K U r a B out W
 have hb:feval E (Arithmetic.push A.zero η) callOutD3471:=
  (callOutExact3471 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨L,zero_add A C _,by rw [(C).add0];exact hBase⟩)
 have hs(i:A.α)(hprev:feval E (Arithmetic.push i η) callOutD3471):feval E (Arithmetic.push (A.succ i) η) callOutD3471:=by
   apply (callOutExact3471 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hi
   have hlt:ltP A i L:=(succ_le_lt A C _ _).mp hi
   have ht:ltP A (A.add start i) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hf⟩:=(callOutExact3471 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ i (hold.trans hp.symm)
   subst old
   have hpL:ltP A p L:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (by rw [←hold];exact add_ge_right A C _ _)
   have hr:=hRead p hpL;rw [queryBase3431,succ_add A C] at hr
   rw [(C).addS] at hf
   have hh:=callBackDataOut A P ρ q b n T (A.add start i) e W F mx K U r a B out (A.add (A.succ mx) p) ctx ht ho hr hf
   rw [shiftedSucc2989 A P] at hh
   refine ⟨p,?_,hh⟩;rw [succ_add A C,←(C).addS];exact hold
 intro i hi
 exact (callOutExact3471 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C callOutD3471 η hb hs i) hi
include P in
theorem callOutExit3471(ρ:A.Env)(q b n T start e W F mx K U r a B L out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start L) T)(ho:leP A out T)
 (hRead:∀p,ltP A p L→ClearV A P mx K U r a B (num M 1) (A.add (queryBase3431 A mx) p)=A.zero∨ClearV A P mx K U r a B (num M 1) (A.add (queryBase3431 A mx) p)=num M 1)
 (hMarker:ClearV A P mx K U r a B (num M 1) (A.succ mx)=num M 2)
 (hBase:ClearFrame A P q b n T start (num M 22) (A.succ n) (A.add (A.succ mx) L) mx K U r a B out W):
 ClearFrame A P q b n T (A.succ (A.add start L)) (num M 23) (A.succ n) (A.succ mx) mx K U r a B out W:=by
 obtain ⟨old,hold,hf⟩:=callOutAll3471 A P ρ q b n T start e W F mx K U r a B L out ctx (lt_le A _ _ hEnd) ho hRead hBase L (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ L (hold.trans ((C).add0 _).symm)
 subst old;rw [(C).add0] at hf
 have hh:=callBackMarkerOut A P ρ q b n T (A.add start L) e W F mx K U r a B out ctx hEnd ho hMarker hf
 rw [scEq3005 A P] at hh;exact hh
#print axioms callOutExact3471
#print axioms callOutAll3471
#print axioms callOutExit3471
end ATG.PAResearch.ROOT3471
