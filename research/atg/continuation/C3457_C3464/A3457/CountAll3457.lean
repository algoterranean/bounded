import CountStep3457
import MetaAll3457
import RoundOut3463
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
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C


















def countMap:TS:=fun j=>match j with
 |0=>.var 1|1=>.var 2|2=>.var 3|3=>.var 4|4=>.add (.var 5) (.var 0)
 |5=>coeffT3356 15|6=>.succ (.var 3)|7=>.succ (.var 0)|8=>.succ (.var 0)|9=>.var 6
 |10=>.var 7|11=>.var 8|12=>.var 0|13=>.var 9|14=>.var 10|_=>.var 11
def countOutD:DFormula:=.imp (dle (.var 0) (.var 9)) (substF countMap countFrameD3439)
def CountCore(j q b n T start mx K U r out W:A.α):Prop:=
 CountFrame A P q b n T (A.add start j) (num M 15) (A.succ n) (A.succ j) (A.succ j) mx K U j r out W
include P in
theorem countOutExact(j q b n T start mx K U r out W:A.α):
 feval E (Arithmetic.push j (metaOutEnv A q b n T start mx K U r out W)) countOutD↔
 (leP A j r→CountCore A P j q b n T start mx K U r out W):=by
 unfold countOutD CountCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,countFrameExact3439]
 simp only [countMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem countOutAll(ρ:A.Env)(q b n T start e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start r) T)(hout:leP A out T)
 (hBase:CountFrame A P q b n T start (num M 15) (A.succ n) (num M 1) (num M 1) mx K U A.zero r out W):
 ∀j,leP A j r→CountCore A P j q b n T start mx K U r out W:=by
 let η:=metaOutEnv A q b n T start mx K U r out W
 have hb:feval E (Arithmetic.push A.zero η) countOutD:=by
   apply (countOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro _
   unfold CountCore;rw [(C).add0,←numOneSucc A P];exact hBase
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) countOutD):feval E (Arithmetic.push (A.succ j) η) countOutD:=by
   apply (countOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j r:=(succ_le_lt A C _ _).mp hj
   have hi:ltP A (A.add start j) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hh:=countZeroOut A P ρ q b n T (A.add start j) e W F mx K U j r out ctx hi hout hlt
     ((countOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [shiftedSucc2989 A P] at hh;exact hh
 intro j hj
 exact (countOutExact A P _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C countOutD η hb hs j) hj
include P in
theorem countOutNext(ρ:A.Env)(q b n T start e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start r) T)(hout:leP A out T)(hr:ltP A r mx)
 (hBase:CountFrame A P q b n T start (num M 15) (A.succ n) (num M 1) (num M 1) mx K U A.zero r out W):
 CountFrame A P q b n T (A.succ (A.add start r)) (num M 16) (A.succ n) (A.succ (A.succ r)) (A.succ (A.succ r)) mx K U (A.succ r) (A.succ r) out W:=by
 have h:=countNextOut A P ρ q b n T (A.add start r) e W F mx K U r out ctx hEnd hout hr
  (countOutAll A P ρ q b n T start e W F mx K U r out ctx (lt_le A _ _ hEnd) hout hBase r (le_refl A C _))
 rw [scEq3005 A P] at h;exact h
include P in
theorem countOutEnd(ρ:A.Env)(q b n T start e W F mx K U out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:ltP A (A.add start mx) T)(hout:leP A out T)
 (hBase:CountFrame A P q b n T start (num M 15) (A.succ n) (num M 1) (num M 1) mx K U A.zero mx out W):
 CountFrame A P q b n T (A.succ (A.add start mx)) q (A.succ n) (A.succ mx) (A.succ mx) mx K U mx mx out W:=by
 have h:=countEndOut A P ρ q b n T (A.add start mx) e W F mx K U out ctx hEnd hout
  (countOutAll A P ρ q b n T start e W F mx K U mx out ctx (lt_le A _ _ hEnd) hout hBase mx (le_refl A C _))
 rw [scEq3005 A P] at h;exact h
#print axioms countOutExact
#print axioms countOutAll
#print axioms countOutNext
#print axioms countOutEnd
end ATG.PAResearch.A3457
