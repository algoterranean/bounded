import CallBack3449
import ClearSyntax3455
namespace ATG.PAResearch.A3449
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















-- free [k,L,q,b,n,T,start,mx,F,r,a,B,W] and existential remaining
-- relative query head, all physical fields in the original packed W.
def callMap:TS:=fun j=>match j with
 |0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
 |5=>coeffT3356 22|6=>.succ (.var 5)|7=>.add (.succ (.var 8)) (.var 0)
 |8=>.var 8|9=>.var 5|10=>.var 9|11=>.var 10|12=>.var 11|13=>.var 12|14=>.zero|_=>.var 13
def callD:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF callMap clearFrameD3455)))
def callEnv(L q b n T start mx F r a B W:A.α):A.Env:=fun j=>match j with
 |0=>L|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|7=>F|8=>r|9=>a|10=>B|_=>W
def CallCore(k L q b n T start mx F r a B W:A.α):Prop:=
 ∃h,A.add k h=L∧ClearFrame A P q b n T (A.add start k) (num M 22) (A.succ n) (A.add (A.succ mx) h) mx n F r a B A.zero W

include P in
theorem callExact(k L q b n T start mx F r a B W:A.α):
 feval E (Arithmetic.push k (callEnv A L q b n T start mx F r a B W)) callD↔
 (leP A k L→CallCore A P k L q b n T start mx F r a B W):=by
 unfold callD CallCore
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (callEnv A L q b n T start mx F r a B W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,clearFrameExact3455]
 simp only [callMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl

include P in
theorem callAll(ρ:A.Env)(q b n T start e W F mx r a B L:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start L) T)
 (hRead:∀p,ltP A p L→ClearV A P mx n F r a B (num M 1) (A.add (queryBase3431 A mx) p)=A.zero∨ClearV A P mx n F r a B (num M 1) (A.add (queryBase3431 A mx) p)=num M 1)
 (hBase:ClearFrame A P q b n T start (num M 22) (A.succ n) (A.add (A.succ mx) L) mx n F r a B A.zero W):
 ∀k,leP A k L→CallCore A P k L q b n T start mx F r a B W:=by
 let η:=callEnv A L q b n T start mx F r a B W
 have hb:feval E (Arithmetic.push A.zero η) callD:=
  (callExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨L,zero_add A C _,by rw [(C).add0];exact hBase⟩)
 have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) callD):feval E (Arithmetic.push (A.succ k) η) callD:=by
   apply (callExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hf⟩:=(callExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ k (hold.trans hp.symm)
   subst old
   have hpL:ltP A p L:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (by rw [←hold];exact add_ge_right A C _ _)
   have hr:=hRead p hpL;rw [queryBase3431,succ_add A C] at hr
   rw [(C).addS] at hf
   have hh:=callBackData A P ρ q b n T (A.add start k) e W F mx r a B (A.add (A.succ mx) p) ctx hi hr hf
   rw [shiftedSucc2989 A P] at hh
   refine ⟨p,?_,hh⟩;rw [succ_add A C,←(C).addS];exact hold
 intro k hk
 exact (callExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C callD η hb hs k) hk

include P in
theorem callExit(ρ:A.Env)(q b n T start e W F mx r a B L:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start L) T)
 (hRead:∀p,ltP A p L→ClearV A P mx n F r a B (num M 1) (A.add (queryBase3431 A mx) p)=A.zero∨ClearV A P mx n F r a B (num M 1) (A.add (queryBase3431 A mx) p)=num M 1)
 (hMarker:ClearV A P mx n F r a B (num M 1) (A.succ mx)=num M 2)
 (hBase:ClearFrame A P q b n T start (num M 22) (A.succ n) (A.add (A.succ mx) L) mx n F r a B A.zero W):
 ClearFrame A P q b n T (A.succ (A.add start L)) (num M 23) (A.succ n) (A.succ mx) mx n F r a B A.zero W:=by
 obtain ⟨old,ho,hf⟩:=callAll A P ρ q b n T start e W F mx r a B L ctx (lt_le A _ _ hEnd) hRead hBase L (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ L (ho.trans ((C).add0 _).symm)
 subst old;rw [(C).add0] at hf
 have hh:=callBackMarker A P ρ q b n T (A.add start L) e W F mx r a B ctx hEnd hMarker hf
 rw [scEq3005 A P] at hh;exact hh

#print axioms callExact
#print axioms callAll
#print axioms callExit
end ATG.PAResearch.A3449
