import StageCap3543
import StageSum3338
namespace ATG.PAResearch.ROOT3551
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338 ATG.PAResearch.L3261
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval beta)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "pw" => powRun A P

-- Each actual stage entry consumes at least one genuine transition.
-- The invariant k ≤ elapsed[k] is reified as literal PA arithmetic.
def stageOrderD3551:DFormula:=
 .imp (dle (.var 0) (.var 1))
   (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
      (dle (.var 1) (.var 0))))
def stageOrderEnv3551(s a b:A.α):A.Env:=fun i=>if i=0 then s else if i=1 then a else b

include P in
theorem stageOrderExact3551(k s a b:A.α):
 feval E (Arithmetic.push k (stageOrderEnv3551 A s a b)) stageOrderD3551↔
 (leP A k s→leP A k (beta E a b k)):=by
 unfold stageOrderD3551
 change (feval E _ (dle _ _)→∃v,feval E (Arithmetic.push v (Arithmetic.push k (stageOrderEnv3551 A s a b))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 constructor
 · rintro ⟨v,hv⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hv
   change v=beta E a b k ∧ leP A k v at hv
   rw [←hv.1];exact hv.2
 · intro hh
   refine ⟨beta E a b k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
   exact ⟨rfl,hh⟩

include P in
theorem stageOrder3551(s a b:A.α)
 (hstep:∀k,ltP A k s→ltP A (beta E a b k) (beta E a b (A.succ k))):
 leP A s (beta E a b s):=by
 let ρ:=stageOrderEnv3551 A s a b
 have base:feval E (Arithmetic.push A.zero ρ) stageOrderD3551:=
   (stageOrderExact3551 A P _ _ _ _).mpr (fun _=>zero_le A C _)
 have step(k:A.α)(hk:feval E (Arithmetic.push k ρ) stageOrderD3551):
   feval E (Arithmetic.push (A.succ k) ρ) stageOrderD3551:=by
   apply (stageOrderExact3551 A P _ _ _ _).mpr
   intro hs
   have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hs
   have hprev:=(stageOrderExact3551 A P _ _ _ _).mp hk (lt_le A _ _ hlt)
   have hnext:leP A (A.succ k) (A.succ (beta E a b k)):=succ_mono A P _ _ hprev
   exact le_trans A C _ _ _ hnext ((succ_le_lt A C _ _).mpr (hstep k hlt))
 exact (stageOrderExact3551 A P _ _ _ _).mp (expanded_induction A C stageOrderD3551 ρ base step s) (le_refl A C _)

-- If YES occurs at actual raw row r before cap B, its stage ordinal
-- i+1 passes the sentinel, provided the represented entry times have
-- actual strict ordering. Does not assert their existence.
include P in
theorem timelyStageAdmitted3551(n h i a b r:A.α)
 (hstep:∀k,ltP A k i→ltP A (beta E a b k) (beta E a b (A.succ k)))
 (hentry:leP A (beta E a b i) r)(hcap:leP A r (pw (A.add n (twoA A)) h)):
 leP A (A.succ i) (A.succ (pw (A.add n (twoA A)) h)):=by
 exact succ_mono A P _ _ (le_trans A C _ _ _ (stageOrder3551 A P i a b hstep) (le_trans A C _ _ _ hentry hcap))
#print axioms stageOrderExact3551
#print axioms stageOrder3551
#print axioms timelyStageAdmitted3551
end ATG.PAResearch.ROOT3551
