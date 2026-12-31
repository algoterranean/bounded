import FrameSyntax3409
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- free [k,h0,q,b,n,T,start,ip,max,W], with existential internal
-- remaining head h and actual row start+k in the literal frame formula.
def rewindMap : TS:=fun j=>match j with
  | 0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
  | 5=>coeffT3356 8|6=>.var 8|7=>.var 0|8=>.var 9|_=>.var 10
def rewindD:DFormula:=.imp (dle (.var 0) (.var 1))
  (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF rewindMap frameD)))
def rewindEnv(h0 q b n T start ip mx W:A.α):A.Env:=fun j=>match j with
  | 0=>h0|1=>q|2=>b|3=>n|4=>T|5=>start|6=>ip|7=>mx|_=>W

def RewindCore(k h0 q b n T start ip mx W:A.α):Prop:=
  ∃h,A.add k h=h0∧WidthFrame A P q b n T (A.add start k) (num M 8) ip h mx W

include P in
theorem rewindExact(k h0 q b n T start ip mx W:A.α):
    feval E (Arithmetic.push k (rewindEnv A h0 q b n T start ip mx W)) rewindD↔
      (leP A k h0→RewindCore A P k h0 q b n T start ip mx W):=by
  unfold rewindD RewindCore
  change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (rewindEnv A h0 q b n T start ip mx W))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply exists_congr;intro h
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval,frameDExact, directFrameExact]
  simp only [rewindMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
  rfl

include P in
theorem rewindStep(ρ:A.Env)(k h0 q b n T start e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hip:leP A ip (sc M n))
    (h0le:leP A h0 mx)(hk:ltP A k h0)(hi:ltP A (A.add start k) T)
    (h:RewindCore A P k h0 q b n T start ip mx W):RewindCore A P (A.succ k) h0 q b n T start ip mx W:=by
  obtain ⟨old,hold,hf⟩:=h
  obtain ⟨p,hp⟩:=hk
  have he:old=A.succ p:=add_cancel_left A C _ _ k (hold.trans hp.symm)
  subst old
  have hpm:leP A (A.succ p) mx:=le_trans A C _ _ _ (by rw [←hold];exact add_ge_right A C _ _) h0le
  have hh:=canonicalBackLeft A P ρ q b n T (A.add start k) e W F ip p mx ctx hi hip hpm hf
  rw [shiftedSucc2989 A P] at hh
  refine ⟨p,?_,hh⟩
  rw [succ_add A C,←(C).addS]
  exact hold

include P in
theorem rewindAll(ρ:A.Env)(h0 q b n T start e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hip:leP A ip (sc M n))
    (hh:leP A h0 mx)(hEnd:leP A (A.add start h0) T)
    (hBase:WidthFrame A P q b n T start (num M 8) ip h0 mx W):
    ∀k,leP A k h0→RewindCore A P k h0 q b n T start ip mx W:=by
  let η:=rewindEnv A h0 q b n T start ip mx W
  have hb:feval E (Arithmetic.push A.zero η) rewindD:=
    (rewindExact A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨h0,zero_add A C _,by rw [(C).add0];exact hBase⟩)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) rewindD):feval E (Arithmetic.push (A.succ k) η) rewindD:=by
    apply (rewindExact A P _ _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k h0:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact rewindStep A P ρ k h0 q b n T start e W F ip mx ctx hip hh hlt hi
      ((rewindExact A P _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  intro k hk
  exact (rewindExact A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C rewindD η hb hs k) hk

include P in
theorem rewindExit(ρ:A.Env)(h0 q b n T start e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hip:leP A ip (sc M n))
    (hh:leP A h0 mx)(hEnd:ltP A (A.add start h0) T)
    (hBase:WidthFrame A P q b n T start (num M 8) ip h0 mx W):
    WidthFrame A P q b n T (A.succ (A.add start h0)) (num M 1) ip (A.succ A.zero) mx W:=by
  obtain ⟨old,ho,hf⟩:=rewindAll A P ρ h0 q b n T start e W F ip mx ctx hip hh (lt_le A _ _ hEnd) hBase h0 (le_refl A C _)
  have he:old=A.zero:=add_cancel_left A C _ _ h0 (ho.trans ((C).add0 h0).symm)
  subst old
  have h:=canonicalBackMarker A P ρ q b n T (A.add start h0) e W F ip mx ctx hEnd hip hf
  rw [scEq3005 A P] at h
  exact h

#print axioms rewindExact
#print axioms rewindStep
#print axioms rewindAll
#print axioms rewindExit
end ATG.PAResearch.A3409
