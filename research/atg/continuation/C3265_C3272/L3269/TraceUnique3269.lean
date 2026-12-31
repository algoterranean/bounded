import StepUnique3269
import RowEquation3269
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C
local notation "H" => expanded_base A C
def boundedEqD3269:DFormula:=.imp (dle (.var 0) (.var 5)) rowEqD3269
include P in
theorem boundedEqExact3269(q b n T Z i W V:A.α):
    feval X (eqEnv3269 A i q b n T Z W V) boundedEqD3269↔
      (leP A i Z→RowEqual3269 A P q b n T Z i W V):=by
  unfold boundedEqD3269
  change (feval X _ (dle _ _)→feval X _ rowEqD3269)↔_
  rw [Arithmetic.dle_eval X H,rowEqExact3269 A P]
  rfl
include P in
theorem traceUnique3269(q b n T Z e W V F:A.α)
    (hz:leP A Z T)
    (hW:PrefixGood3253 A P q b n T T e W F)
    (hV:PrefixGood3253 A P q b n Z Z e V F)
    (hl:∀i,ltP A i Z→LiveAt3261 A P q b n Z V i):
    ∀i,leP A i Z→RowEqual3269 A P q b n T Z i W V:=by
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then Z else if j=5 then W else V
  have env(i:A.α):Arithmetic.push i ρ=eqEnv3269 A i q b n T Z W V:=by
    funext j;rcases j with _|_|_|_|_|_|_|j<;>rfl
  have hb:feval X (Arithmetic.push A.zero ρ) boundedEqD3269:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e boundedEqD3269) (env A.zero))
    exact (boundedEqExact3269 A P _ _ _ _ _ _ _ _).mpr (fun _=>rowZero3269 A P q b n T Z e W V F hW hV hz)
  have hs(i:A.α)(hh:feval X (Arithmetic.push i ρ) boundedEqD3269):
      feval X (Arithmetic.push (A.succ i) ρ) boundedEqD3269:=by
    have hh':=Eq.mp (congrArg (fun e:A.Env=>feval X e boundedEqD3269) (env i)) hh
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e boundedEqD3269) (env (A.succ i)))
    apply (boundedEqExact3269 A P _ _ _ _ _ _ _ _).mpr
    intro hi
    have hi':ltP A i Z:=(succ_le_lt A C _ _).mp hi
    rw [←scEq3005 A P]
    exact stepLiveUnique3269 A P q b n T Z i e W V F
      ((boundedEqExact3269 A P _ _ _ _ _ _ _ _).mp hh' (lt_le A _ _ hi')) hi' hz hW hV (hl i hi')
  intro i hi
  have hh:=expanded_induction A C boundedEqD3269 ρ hb hs i
  exact (boundedEqExact3269 A P _ _ _ _ _ _ _ _).mp
    (Eq.mp (congrArg (fun e:A.Env=>feval X e boundedEqD3269) (env i)) hh) hi
#print axioms boundedEqExact3269
#print axioms traceUnique3269
end ATG.PAResearch.L3269
