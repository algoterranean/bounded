import BlankSyntax3425
namespace ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3409
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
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



-- free [k,n+1,q,b,n,T,start,mx,W]; witness remaining input h
def inputBackMap : TS:=fun j=>match j with
 | 0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
 | 5=>coeffT3356 10|6=>.var 0|7=>.succ (.succ (.var 8))|8=>.var 8|_=>.var 9
def inputBackD:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF inputBackMap blankFrameD)))
def inputBackEnv(h0 q b n T start mx W:A.α):A.Env:=fun j=>match j with
 | 0=>h0|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|_=>W
def InputBackCore(k h0 q b n T start mx W:A.α):Prop:=
 ∃h,A.add k h=h0∧BlankQueryFrame A P q b n T (A.add start k) (num M 10) h mx W
include P in
theorem inputBackExact(k h0 q b n T start mx W:A.α):
 feval E (Arithmetic.push k (inputBackEnv A h0 q b n T start mx W)) inputBackD↔
 (leP A k h0→InputBackCore A P k h0 q b n T start mx W):=by
 unfold inputBackD InputBackCore
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (inputBackEnv A h0 q b n T start mx W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,blankFrameDExact,blankDirectExact]
 simp only [inputBackMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem inputBackAll(ρ:A.Env)(h0 q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hip:leP A h0 (sc M n))
 (hEnd:leP A (A.add start h0) T)
 (hBase:BlankQueryFrame A P q b n T start (num M 10) h0 mx W):
 ∀k,leP A k h0→InputBackCore A P k h0 q b n T start mx W:=by
 let η:=inputBackEnv A h0 q b n T start mx W
 have hb:feval E (Arithmetic.push A.zero η) inputBackD:=
  (inputBackExact A P _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨h0,zero_add A C _,by rw [(C).add0];exact hBase⟩)
 have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) inputBackD):feval E (Arithmetic.push (A.succ k) η) inputBackD:=by
  apply (inputBackExact A P _ _ _ _ _ _ _ _ _).mpr
  intro hk
  have hlt:ltP A k h0:=(succ_le_lt A C _ _).mp hk
  have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
  obtain ⟨old,hold,hf⟩:=(inputBackExact A P _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
  obtain ⟨p,hp⟩:=hlt
  have he:old=A.succ p:=add_cancel_left A C _ _ k (hold.trans hp.symm)
  subst old
  have hpm:leP A (A.succ p) (sc M n):=le_trans A C _ _ _ (by rw [←hold];exact add_ge_right A C _ _) hip
  have hh:=inputBackLeft A P ρ q b n T (A.add start k) e W F p mx ctx hi hpm hf
  rw [shiftedSucc2989 A P] at hh
  refine ⟨p,?_,hh⟩
  rw [succ_add A C,←(C).addS]
  exact hold
 intro k hk
 exact (inputBackExact A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C inputBackD η hb hs k) hk
include P in
theorem inputBackExit(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start (sc M n)) T)
 (hBase:MarkedWidthFrame A P q b n T start (sc M n) mx W):
 BlankQueryFrame A P q b n T (A.succ (A.add start (sc M n))) (num M 11) (A.succ A.zero) mx W:=by
 obtain ⟨old,ho,hf⟩:=inputBackAll A P ρ (sc M n) q b n T start e W F mx ctx (le_refl A C _) (lt_le A _ _ hEnd) hBase (sc M n) (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ (sc M n) (ho.trans ((C).add0 _).symm)
 subst old
 have hh:=inputBackMarker A P ρ q b n T (A.add start (sc M n)) e W F mx ctx hEnd hf
 rw [scEq3005 A P] at hh
 exact hh
#print axioms inputBackExact
#print axioms inputBackAll
#print axioms inputBackExit
end ATG.PAResearch.A3425
