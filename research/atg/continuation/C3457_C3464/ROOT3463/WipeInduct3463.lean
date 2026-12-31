import SealWipeOut3463
import AppendSyntax3447
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.D3356
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open Arithmetic (feval teval)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- Free [i,q,b,n,T,start,mx,k,U,r,a,B,out,W,c]; bound z remaining width.
def wipeMap3463:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 1)
 |5=>coeffT3356 21|6=>.succ (.var 4)|7=>.var 0
 |8=>.add (appendBaseT3447 (.var 7) (.var 8)) (.var 11)
 |9=>.var 7|10=>.var 8|11=>.var 9|12=>.var 0|13=>.var 10|14=>.succ (.var 11)
 |15=>.var 12|16=>coeffT3356 1|17=>.var 13|_=>.var 14
def wipeD3463:DFormula:=.imp (dle (.var 0) (.var 14))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 15)) (substF wipeMap3463 appendFrameD3447)))
def wipeEnv3463(q b n T start mx k U r a B out W c:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>mx|6=>k|7=>U|8=>r|9=>a|10=>B|11=>out|12=>W|_=>c
def WipeCore3463(i q b n T start mx k U r a B out W c:A.α):Prop:=
 ∃z,A.add i z=c∧
 AppendFrame A P q b n T (A.add start i) (num M 21) (A.succ n) z
 (A.add (appendBase3447 A mx k) a) mx k U z r (A.succ a) B (oneA A) out W
include P in
theorem wipeExact3463(i q b n T start mx k U r a B out W c:A.α):
 feval E (Arithmetic.push i (wipeEnv3463 A q b n T start mx k U r a B out W c)) wipeD3463↔
 (leP A i c→WipeCore3463 A P i q b n T start mx k U r a B out W c):=by
 unfold wipeD3463 WipeCore3463
 change (feval E _ (dle _ _)→∃z,feval E (Arithmetic.push z (Arithmetic.push i (wipeEnv3463 A q b n T start mx k U r a B out W c))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro z
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,appendFrameExact3447]
 simp only [wipeMap3463,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,oneA_num A P,appendBaseT3447,appendBase3447,queryBase3431]
 rfl
include P in
theorem wipeAll3463(ρ:A.Env)(q b n T start e W F mx k U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start c) T)(ho:leP A out T)(hbit:(M).bit a B)
 (hBase:AppendFrame A P q b n T start (num M 21) (A.succ n) c (A.add (appendBase3447 A mx k) a) mx k U c r (A.succ a) B (oneA A) out W):
 ∀i,leP A i c→WipeCore3463 A P i q b n T start mx k U r a B out W c:=by
 let η:=wipeEnv3463 A q b n T start mx k U r a B out W c
 have hb:feval E (Arithmetic.push A.zero η) wipeD3463:=
   (wipeExact3463 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    (fun _=>⟨c,zero_add A C _,by rw [(C).add0];exact hBase⟩)
 have hs(i:A.α)(hp:feval E (Arithmetic.push i η) wipeD3463):feval E (Arithmetic.push (A.succ i) η) wipeD3463:=by
   apply (wipeExact3463 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hi
   have hlt:ltP A i c:=(succ_le_lt A C _ _).mp hi
   have ht:ltP A (A.add start i) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hf⟩:=(wipeExact3463 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt)
   obtain ⟨z,hz⟩:=hlt
   have he:old=A.succ z:=add_cancel_left A C _ _ i (hold.trans hz.symm)
   subst old
   have hn:=wipeStepOut3463 A P ρ q b n T (A.add start i) e W F mx k U z r a B out ctx ht ho hbit hf
   rw [scEq3005 A P] at hn
   refine ⟨z,?_,?_⟩
   · rw [succ_add A C,←(C).addS];exact hold
   · simpa only [(C).addS] using hn
 intro i hi
 exact (wipeExact3463 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C wipeD3463 η hb hs i) hi
include P in
theorem wipeExit3463(ρ:A.Env)(q b n T start e W F mx k U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start c) T)(ho:leP A out T)(hbit:(M).bit a B)
 (hBase:AppendFrame A P q b n T start (num M 21) (A.succ n) c (A.add (appendBase3447 A mx k) a) mx k U c r (A.succ a) B (oneA A) out W):
 ClearFrame A P q b n T (A.succ (A.add start c)) (num M 22) (A.succ n) (A.add (appendBase3447 A mx k) a) mx k U r (A.succ a) B out W:=by
 obtain ⟨z,hz,hf⟩:=wipeAll3463 A P ρ q b n T start e W F mx k U c r a B out ctx (lt_le A _ _ hEnd) ho hbit hBase c (le_refl A C _)
 have he:z=A.zero:=add_cancel_left A C _ _ c (hz.trans ((C).add0 _).symm)
 subst z
 have hh:=wipeOriginOut3463 A P ρ q b n T (A.add start c) e W F mx k U r a B out ctx hEnd ho hbit hf
 rw [scEq3005 A P] at hh
 exact hh
#print axioms wipeExact3463
#print axioms wipeAll3463
#print axioms wipeExit3463
end ATG.PAResearch.ROOT3463
