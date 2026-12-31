import RoundStep3433
import RoundSyntax3439
namespace ATG.PAResearch.A3433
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







-- free [k,q,b,n,T,start,mx,F,W] and existential remaining metadata head.
def metaMap:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 1)
 |5=>coeffT3356 14|6=>.succ (.var 4)|7=>.var 0|8=>.var 7|9=>.var 4|10=>.var 8|_=>.var 9
def metaD:DFormula:=.imp (dle (.var 0) (.var 6))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 7)) (substF metaMap roundFrameD3439)))
def metaEnv(q b n T start mx F W:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>mx|6=>F|_=>W
def MetaCore(k q b n T start mx F W:A.α):Prop:=
 ∃h,A.add k h=mx∧RoundFrame A P q b n T (A.add start k) (num M 14) (A.succ n) h mx n F W

include P in
theorem metaExact(k q b n T start mx F W:A.α):
 feval E (Arithmetic.push k (metaEnv A q b n T start mx F W)) metaD↔
 (leP A k mx→MetaCore A P k q b n T start mx F W):=by
 unfold metaD MetaCore
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (metaEnv A q b n T start mx F W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,roundFrameExact3439]
 simp only [metaMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl

include P in
theorem metaAll(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start mx) T)
 (hBase:RoundFrame A P q b n T start (num M 14) (A.succ n) mx mx n F W):
 ∀k,leP A k mx→MetaCore A P k q b n T start mx F W:=by
 let η:=metaEnv A q b n T start mx F W
 have hb:feval E (Arithmetic.push A.zero η) metaD:=
   (metaExact A P _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨mx,zero_add A C _,by rw [(C).add0];exact hBase⟩)
 have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) metaD):feval E (Arithmetic.push (A.succ k) η) metaD:=by
   apply (metaExact A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k mx:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hf⟩:=(metaExact A P _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ k (hold.trans hp.symm)
   subst old
   have hpm:leP A (A.succ p) mx:=by rw [←hold];exact add_ge_right A C _ _
   have hh:=metaLeft A P ρ q b n T (A.add start k) e W F mx p ctx hi hpm hf
   rw [shiftedSucc2989 A P] at hh
   refine ⟨p,?_,hh⟩;rw [succ_add A C,←(C).addS];exact hold
 intro k hk
 exact (metaExact A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C metaD η hb hs k) hk

include P in
theorem metaExit(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start mx) T)
 (hBase:RoundFrame A P q b n T start (num M 14) (A.succ n) mx mx n F W):
 RoundFrame A P q b n T (A.succ (A.add start mx)) (num M 15) (A.succ n) (A.succ A.zero) mx n F W:=by
 obtain ⟨old,ho,hf⟩:=metaAll A P ρ q b n T start e W F mx ctx (lt_le A _ _ hEnd) hBase mx (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ mx (ho.trans ((C).add0 _).symm)
 subst old
 have hh:=metaMarker A P ρ q b n T (A.add start mx) e W F mx ctx hEnd hf
 rw [scEq3005 A P] at hh
 exact hh

#print axioms metaExact
#print axioms metaAll
#print axioms metaExit
end ATG.PAResearch.A3433
