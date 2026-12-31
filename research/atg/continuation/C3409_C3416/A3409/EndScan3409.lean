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

-- free [k,d,q,b,n,T,start,ip,h0,mx,W]. Exact row start+k,
-- actual head h0+k, state9. Remaining gap d paid by h0+d=mx+1.
def endMap : TS:=fun j=>match j with
  | 0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 0)
  | 5=>coeffT3356 9|6=>.var 7|7=>.add (.var 8) (.var 0)|8=>.var 9|_=>.var 10
def endD:DFormula:=.imp (dle (.var 0) (.var 1)) (substF endMap frameD)
def endEnv(d q b n T start ip h0 mx W:A.α):A.Env:=fun j=>match j with
  | 0=>d|1=>q|2=>b|3=>n|4=>T|5=>start|6=>ip|7=>h0|8=>mx|_=>W

include P in
theorem endExact(k d q b n T start ip h0 mx W:A.α):
    feval E (Arithmetic.push k (endEnv A d q b n T start ip h0 mx W)) endD↔
    (leP A k d→WidthFrame A P q b n T (A.add start k) (num M 9) ip (A.add h0 k) mx W):=by
  unfold endD
  change (feval E _ (dle _ _)→feval E _ (substF endMap frameD))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  rw [Arithmetic.substF_eval,frameDExact,directFrameExact]
  simp only [endMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
  rfl

include P in
theorem endAll(ρ:A.Env)(d h0 q b n T start e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hip:leP A ip (sc M n))
    (hh:ltP A A.zero h0)(hgap:A.add h0 d=A.succ mx)(hEnd:leP A (A.add start d) T)
    (hBase:WidthFrame A P q b n T start (num M 9) ip h0 mx W):
    ∀k,leP A k d→WidthFrame A P q b n T (A.add start k) (num M 9) ip (A.add h0 k) mx W:=by
  let η:=endEnv A d q b n T start ip h0 mx W
  have hb:feval E (Arithmetic.push A.zero η) endD:=
    (endExact A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0,(C).add0];exact hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) endD):feval E (Arithmetic.push (A.succ k) η) endD:=by
    apply (endExact A P _ _ _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k d:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    have hpos:ltP A A.zero (A.add h0 k):=lt_le_trans A C _ _ _ hh (add_ge_left A _ _)
    have hhead:leP A (A.add h0 k) mx:=(lt_succ_le A C _ _).mp (hgap ▸ add_lt_mono_left A C _ _ h0 hlt)
    have he:=canonicalEndRight A P ρ q b n T (A.add start k) e W F ip (A.add h0 k) mx ctx hi hip hpos hhead
      ((endExact A P _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
    rw [shiftedSucc2989 A P,←(C).addS] at he
    exact he
  intro k hk
  exact (endExact A P _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C endD η hb hs k) hk

include P in
theorem endBlank(ρ:A.Env)(d h0 q b n T start e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hip:leP A ip (sc M n))
    (hh:ltP A A.zero h0)(hgap:A.add h0 d=A.succ mx)(hEnd:leP A (A.add start d) T)
    (hBase:WidthFrame A P q b n T start (num M 9) ip h0 mx W):
    WidthFrame A P q b n T (A.add start d) (num M 9) ip (A.succ mx) mx W:=by
  have h:=endAll A P ρ d h0 q b n T start e W F ip mx ctx hip hh hgap hEnd hBase d (le_refl A C _)
  rwa [hgap] at h

#print axioms endExact
#print axioms endAll
#print axioms endBlank
end ATG.PAResearch.A3409
