import PositiveBridge3321
namespace ATG.PAResearch.L3338
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.TerminalFormula
open Arithmetic (feval beta)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

-- Literal PA induction for an internally long represented cumulative
-- stage-time sequence; no external Nat iteration.
def stageSumD3338:DFormula:=
  .imp (dle (.var 0) (.var 1))
    (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
      (dle (.var 0) (.mul (.var 1) (.var 5)))))
def sumBaseEnv3338(A:Arithmetic.{0})(s a b c:A.α):A.Env:=
  fun i=>if i=0 then s else if i=1 then a else if i=2 then b else c

theorem stageSumExact3338(k s a b c:A.α):
    feval E (Arithmetic.push k (sumBaseEnv3338 A s a b c)) stageSumD3338 ↔
    (leP A k s→leP A (beta E a b k) (A.mul k c)):=by
  unfold stageSumD3338
  change (feval E _ (dle _ _)→∃v,feval E (Arithmetic.push v (Arithmetic.push k (sumBaseEnv3338 A s a b c))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  constructor
  · rintro ⟨v,hv⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hv
    change v=beta E a b k ∧ leP A v (A.mul k c) at hv
    rw [←hv.1]
    exact hv.2
  · intro h
    refine ⟨beta E a b k,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
    exact ⟨rfl,h⟩

theorem stageSum3338(s a b c:A.α)
    (hzero:beta E a b A.zero=A.zero)
    (hstep:∀k,ltP A k s→leP A (beta E a b (A.succ k)) (A.add (beta E a b k) c)):
    leP A (beta E a b s) (A.mul s c):=by
  let ρ:=sumBaseEnv3338 A s a b c
  have hb:feval E (Arithmetic.push A.zero ρ) stageSumD3338:=by
    apply (stageSumExact3338 A P _ _ _ _ _).mpr
    intro _
    rw [hzero,zero_mul A C]
    exact le_refl A C _
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) stageSumD3338):
      feval E (Arithmetic.push (A.succ k) ρ) stageSumD3338:=by
    apply (stageSumExact3338 A P _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hp:=(stageSumExact3338 A P _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
    have hm:=add_mono_left A C _ _ c hp
    rw [add_comm A C c (beta E a b k),add_comm A C c (A.mul k c)] at hm
    have he: A.mul (A.succ k) c=A.add (A.mul k c) c:=by
      rw [mul_comm A C (A.succ k) c,(C).mulS,mul_comm A C c k]
    rw [he]
    exact le_trans A C _ _ _ (hstep k hlt) hm
  exact (stageSumExact3338 A P _ _ _ _ _).mp (expanded_induction A C stageSumD3338 ρ hb hs s) (le_refl A C _)

-- The actual cumulative timeline through all stages ≤S fits one
-- polynomial, if the internal represented phase elapsed increments do.
theorem fullStageBudget3338(n h c a b:A.α)
    (hh:leP A (oneA A) h)
    (hzero:beta E a b A.zero=A.zero)
    (hstep:∀k,ltP A k (A.succ (pw (A.add n (twoA A)) h))→
      leP A (beta E a b (A.succ k))
        (A.add (beta E a b k) (pw (A.add (pw (A.add n (twoA A)) h) (A.add n (twoA A))) c))):
    leP A (beta E a b (A.succ (pw (A.add n (twoA A)) h)))
      (pw (A.add n (twoA A)) (A.mul (A.succ h) (A.succ c))):=by
  let B:=A.add n (twoA A)
  let S:=pw B h
  let Q:=A.add S B
  have hB:leP A (oneA A) B:=le_trans A C _ _ _
    (lt_le A _ _ (lt_self_succ A C _)) (add_ge_right A C _ _)
  have h1:leP A (A.succ S) Q:=by
    change leP A (A.succ S) (A.add S B)
    have hm:=add_mono_left A C _ _ S hB
    change leP A (A.add S (A.succ A.zero)) (A.add S B) at hm
    rw [(C).addS,(C).add0] at hm
    exact hm
  have h2:=stageSum3338 A P (A.succ S) a b (pw Q c) hzero hstep
  have h3:=mul_mono_left A C _ _ (pw Q c) h1
  rw [mul_comm A C (pw Q c) (A.succ S),mul_comm A C (pw Q c) Q] at h3
  rw [←power_succ] at h3
  exact le_trans A C _ _ _ h2 (le_trans A C _ _ _ h3
    (stageOverhead3321 A P n h (A.succ c) hh))
#print axioms stageSumExact3338
#print axioms stageSum3338
#print axioms fullStageBudget3338
end ATG.PAResearch.L3338
