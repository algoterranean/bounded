import Body3229
import PrefixFormula3253
import FreezeGood3253
import InitialGrid3253
import StepKeep3253
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
include P in
theorem prefixStart3253(q b n T e R F:A.α)(h:Static3229 A P q b e R)(hF:(M).length F=A.succ n):
    ∃W,PrefixGood3253 A P q b n T A.zero e W F:=by
  obtain ⟨W,hW,hS,hShape,hInit⟩:=initialGrid3253 A P q b n T e R F h
  refine ⟨W,hS,hF,actual_last_bit A P F _ hF,hW,actual_last_bit A P W _ hW,hInit,?_,?_⟩
  · intro i hi
    have he:i=A.zero:=le_antisymm A C _ _ hi (zero_le A C _)
    subst i;exact hShape
  · intro i hi;exact False.elim (not_lt_zero A C _ hi)
include P in
theorem prefixAdvance3253(q b n T k e W F:A.α)(hk:ltP A k T)
    (h:PrefixGood3253 A P q b n T k e W F):
    ∃V,PrefixGood3253 A P q b n T (A.succ k) e V F:=by
  have hShape:=h.shape k (le_refl A C _)
  obtain ⟨s,hs,hbit⟩:=hShape.1
  have hstate: (M).bit (stateAtI M q b n T k s) W:=(hbit s hs).mpr rfl
  have hnext:∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
    (GridKeep3253 A P q b n T (A.succ k) W V)∧shapeI2997 M q b n T (A.succ k) V∧
    Static3229 A P q b e V∧
    Eval M (stepEnvI M q b n T k A.zero) (stringsI M e V F) (dynStep .decision (free 4) 0):=by
    by_cases hl:ltP A s q
    · obtain ⟨V,hV,hr,hkeep,hsh,hstat,hstep⟩:=liveGood3253 A P q b n T k e W F s h.static hShape hk hl hstate
      exact ⟨V,hV,⟨hr,hkeep⟩,hsh,hstat,hstep⟩
    · obtain ⟨V,hV,hr,hkeep,hsh,hstat,hstep⟩:=freezeGood3253 A P q b n T W F k s e h.static hShape hk hs (not_lt_le A C _ _ hl) hstate
      exact ⟨V,hV,⟨hr,hkeep⟩,hsh,hstat,hstep⟩
  obtain ⟨V,hV,hKeep,hSh,hStat,hStep⟩:=hnext
  have hn0:A.zero≠A.succ k:=Ne.symm ((C).noZero _)
  refine ⟨V,hStat,h.lenF,h.markF,hV,actual_last_bit A P V _ hV,
      gridInit3253 A P q b n T (A.succ k) W V e F hKeep hn0 h.init,?_,?_⟩
  · intro i hi
    rcases (le_succ_cases A C _ _).mp hi with hle|he
    · have hlt:ltP A i (A.succ k):=(lt_succ_le A C _ _).mpr hle
      exact gridShape3253 A P q b n T (A.succ k) W V i hKeep
        (le_trans A C _ _ _ hle (lt_le A _ _ hk)) ((strictPA3085 A P _ _).mpr hlt).2 (h.shape i hle)
    · subst i;exact hSh
  · intro i hi
    rcases (lt_succ_cases A C _ _).mp hi with hlt|he
    · have hne:i≠A.succ k:=((strictPA3085 A P _ _).mpr hi).2
      have hn':A.succ i≠A.succ k:=fun he=>((strictPA3085 A P _ _).mpr hlt).2 ((C).inj _ _ he)
      exact gridStep3253 A P q b n T (A.succ k) W V e F i hKeep (lt_trans A C _ _ _ hlt hk) hne hn' (h.step i hlt)
    · subst i;exact hStep

-- actual literal PA induction formula: free [k,q,b,n,T,e,F].
-- when k≤T, some physical marked W passes the exact original-prefix checker.
def prefixNMap3253:TS
  | 0=>.var 2 | 1=>.var 3 | 2=>.var 4 | 3=>.var 5 | 4=>.var 1 | _=>.zero
def prefixSMap3253:TS
  | 0=>.var 6 | 1=>.var 0 | _=>.var 7
def prefixD3253:DFormula:=.imp (dle (.var 0) (.var 4))
  (.ex (trueChecker3157 prefixFormula3253 prefixNMap3253 prefixSMap3253))
def prefixEnv3253(k q b n T e F:A.α):A.Env
  | 0=>k | 1=>q | 2=>b | 3=>n | 4=>T | 5=>e | _=>F
include P in
theorem prefixDExact3253(k q b n T e F:A.α):
    feval E (prefixEnv3253 A k q b n T e F) prefixD3253↔
      (leP A k T→∃W,PrefixGood3253 A P q b n T k e W F):=by
  unfold prefixD3253
  change (feval E _ (dle _ _)→∃W,feval E (Arithmetic.push W (prefixEnv3253 A k q b n T e F))
    (trueChecker3157 _ _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply exists_congr;intro W
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) prefixNMap3253=
      stepEnvI M q b n T k A.zero:=by funext j;rcases j with _|_|_|_|_|j<;>rfl
  have hs:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) prefixSMap3253=
      stringsI M e W F:=by funext j;rcases j with _|_|j<;>rfl
  rw [hn,hs]
  exact prefixExact3253 A P q b n T k e W F
include P in
theorem prefixTotal3253(q b n T e R F:A.α)(h:Static3229 A P q b e R)(hF:(M).length F=A.succ n):
    ∃W,PrefixGood3253 A P q b n T T e W F:=by
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then e else F
  have env(k:A.α):Arithmetic.push k ρ=prefixEnv3253 A k q b n T e F:=by
    funext j;rcases j with _|_|_|_|_|_|j<;>rfl
  have hb:feval E (Arithmetic.push A.zero ρ) prefixD3253:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval E e prefixD3253) (env A.zero))
    exact (prefixDExact3253 A P _ _ _ _ _ _ _).mpr (fun _=>prefixStart3253 A P q b n T e R F h hF)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) prefixD3253):
    feval E (Arithmetic.push (A.succ k) ρ) prefixD3253:=by
    have hprev':=Eq.mp (congrArg (fun e:A.Env=>feval E e prefixD3253) (env k)) hprev
    apply Eq.mpr (congrArg (fun e:A.Env=>feval E e prefixD3253) (env (A.succ k)))
    apply (prefixDExact3253 A P _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k T:=(succ_le_lt A C _ _).mp hk
    obtain ⟨W,hW⟩:=(prefixDExact3253 A P _ _ _ _ _ _ _).mp hprev' (lt_le A _ _ hlt)
    exact prefixAdvance3253 A P q b n T k e W F hlt hW
  have hh:=expanded_induction A C prefixD3253 ρ hb hs T
  have hh':=Eq.mp (congrArg (fun e:A.Env=>feval E e prefixD3253) (env T)) hh
  exact (prefixDExact3253 A P _ _ _ _ _ _ _).mp hh' (le_refl A C _)

include P in
theorem actualTraceTotal3253(q b n T e R F:A.α)(h:Static3229 A P q b e R)(hF:(M).length F=A.succ n):
    ∃W,Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .decision):=by
  obtain ⟨W,hW⟩:=prefixTotal3253 A P q b n T e R F h hF
  refine ⟨W,?_,(bodyExact3229 A P q b n T e W F).mpr ⟨hW.lenF,hW.markF,hW.lenW,hW.markW,hW.init,hW.shape,hW.step⟩⟩
  exact (formula_local _ (staticFormula_scoped .decision)
    (n:=stepEnvI M q b n T A.zero A.zero) (n':=fun i=>if i=0 then q else b)
    (s:=stringsI M e W F) (s':=fun i=>if i=0 then e else W)
    (by intro j hj;interval_cases j<;>rfl) (by intro j hj;interval_cases j<;>rfl)).mpr hW.static

#print axioms prefixStart3253
#print axioms prefixAdvance3253
#print axioms prefixDExact3253
#print axioms prefixTotal3253
#print axioms actualTraceTotal3253
end ATG.PAResearch.L3253
