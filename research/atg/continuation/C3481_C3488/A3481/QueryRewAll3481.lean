import QueryRew3481
import CallInductOut3471
import OutputPrefixInduct3463
namespace ATG.PAResearch.A3481
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3377 ATG.PAResearch.D3356 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- The state is a supplied internal ordinal, not a standard numeral.
-- Environment [i,L,q,b,n,T,start,mx,K,U,r,a,B,out,W,s], ex h.
def qrewAllMap3481:TS:=fun j=>match j with
 |0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
 |5=>.var 16|6=>.succ (.var 5)|7=>.add (.succ (.var 8)) (.var 0)
 |8=>.var 8|9=>.var 9|10=>.var 10|11=>.var 11|12=>.var 12|13=>.var 13|14=>.var 14|_=>.var 15
def qrewAllD3481:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF qrewAllMap3481 clearFrameD3455)))
def qrewEnv3481(L q b n T start mx K U r a B out W s:A.α):A.Env:=fun j=>
 if j=14 then s else callOutEnv3471 A L q b n T start mx K U r a B out W j
def QrewCore3481(i L q b n T start mx K U r a B out W s:A.α):Prop:=
 ∃h,A.add i h=L∧ClearFrame A P q b n T (A.add start i) s (A.succ n) (A.add (A.succ mx) h) mx K U r a B out W
include P in
theorem qrewExact3481(i L q b n T start mx K U r a B out W s:A.α):
 feval E (Arithmetic.push i (qrewEnv3481 A L q b n T start mx K U r a B out W s)) qrewAllD3481↔
 (leP A i L→QrewCore3481 A P i L q b n T start mx K U r a B out W s):=by
 unfold qrewAllD3481 QrewCore3481
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push i (qrewEnv3481 A L q b n T start mx K U r a B out W s))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,clearFrameExact3455]
 simp only [qrewAllMap3481,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,qrewEnv3481,callOutEnv3471]
 rfl
include P in
theorem qrewAll3481(q0 b0 E0 R0 n T start e W F mx K U r a B out L:A.α)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hsg:sg<2)(hEnd:leP A (A.add start L) T)(ho:leP A out T)
 (hr:leP A r mx)(hL:leP A L (A.add K a))
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start
  (qrewState3481 A P q0 sg) (A.succ n) (A.add (A.succ mx) L) mx K U r a B out W):
 ∀i,leP A i L→QrewCore3481 A P i L (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start mx K U r a B out W (qrewState3481 A P q0 sg):=by
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let s:=qrewState3481 A P q0 sg
 let η:=qrewEnv3481 A L q b n T start mx K U r a B out W s
 have hb:feval E (Arithmetic.push A.zero η) qrewAllD3481:=
   (qrewExact3481 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨L,zero_add A C _,by rw [(C).add0];exact hf⟩)
 have hs(i:A.α)(hprev:feval E (Arithmetic.push i η) qrewAllD3481):feval E (Arithmetic.push (A.succ i) η) qrewAllD3481:=by
   apply (qrewExact3481 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hi
   have hlt:ltP A i L:=(succ_le_lt A C _ _).mp hi
   have ht:ltP A (A.add start i) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hFrame⟩:=(qrewExact3481 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ i (hold.trans hp.symm)
   subst old
   have hpL:ltP A p L:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (by rw [←hold];exact add_ge_right A C _ _)
   have hrD:=clearMergedData3455 A P mx K U r a B p hr (lt_le_trans A C _ _ _ hpL hL)
   rw [queryBase3431,succ_add A C] at hrD
   rw [(C).addS] at hFrame
   have hh:=qrewDataEither3481 A P q0 b0 E0 R0 n T (A.add start i) e W F mx K U r a B out (A.add (A.succ mx) p) sg ctx ht hsg ho hrD hFrame
   rw [←(C).addS] at hh
   refine ⟨p,?_,hh⟩
   rw [succ_add A C,←(C).addS];exact hold
 intro i hi
 exact (qrewExact3481 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C qrewAllD3481 η hb hs i) hi

include P in
theorem qrewMarkerFrame3481(q0 b0 E0 R0 n T start e W F mx K U r a B out L:A.α)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hsg:sg<2)(hEnd:leP A (A.add start L) T)(ho:leP A out T)
 (hr:leP A r mx)(hL:leP A L (A.add K a))
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start
   (qrewState3481 A P q0 sg) (A.succ n) (A.add (A.succ mx) L) mx K U r a B out W):
 ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add start L)
   (qrewState3481 A P q0 sg) (A.succ n) (A.succ mx) mx K U r a B out W:=by
 obtain ⟨old,hold,hFrame⟩:=qrewAll3481 A P q0 b0 E0 R0 n T start e W F mx K U r a B out L sg ctx hsg hEnd ho hr hL hf L (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ _ (hold.trans ((C).add0 _).symm)
 subst old;rw [(C).add0] at hFrame
 exact hFrame

#print axioms qrewExact3481
#print axioms qrewAll3481
#print axioms qrewMarkerFrame3481
end ATG.PAResearch.A3481
