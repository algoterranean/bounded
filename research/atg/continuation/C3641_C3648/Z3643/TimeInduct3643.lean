import MacroBudget3643
import RoundBudget3535
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525  ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.L2581 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval beta)
open scoped Classical
set_option maxHeartbeats 1200000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- literal induction on an actual represented beta history, not a
-- standard finite iteration of a meta-level recurrence.
def timeBoundD3643:DFormula:=
 .imp (dle (.var 0) (.var 1)) (.ex
  (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (dle (.var 0) (.add (.var 5) (.mul (.var 1) (.var 6))))))
def timeEnv3643(h a b start B:A.α):A.Env:=fun j=>match j with |0=>h|1=>a|2=>b|3=>start|_=>B
include P in
theorem timeBoundExact3643(k h a b start B:A.α):
 feval E (Arithmetic.push k (timeEnv3643 A h a b start B)) timeBoundD3643↔
 (leP A k h→leP A (beta E a b k) (A.add start (A.mul k B))):=by
 unfold timeBoundD3643
 change (feval E _ (dle _ _)→∃v,feval E (Arithmetic.push v (Arithmetic.push k (timeEnv3643 A h a b start B))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 constructor
 · rintro ⟨v,hv⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hv
   change v=beta E a b k∧leP A v (A.add start (A.mul k B)) at hv
   rw [←hv.1];exact hv.2
 · intro hh
   refine ⟨beta E a b k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
   exact ⟨rfl,hh⟩
include P in
theorem representedTimeBound3643(h a b start B:A.α)
 (h0:beta E a b A.zero=start)
 (hStep:∀k,ltP A k h→leP A (beta E a b (A.succ k)) (A.add (beta E a b k) B)):
 leP A (beta E a b h) (A.add start (A.mul h B)):=by
 let ρ:=timeEnv3643 A h a b start B
 have hb:feval E (Arithmetic.push A.zero ρ) timeBoundD3643:=
   (timeBoundExact3643 A P A.zero h a b start B).mpr (fun _=>by rw [h0,zero_mul A C,(C).add0];exact le_refl A C _)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) timeBoundD3643):feval E (Arithmetic.push (A.succ k) ρ) timeBoundD3643:=by
   apply (timeBoundExact3643 A P (A.succ k) h a b start B).mpr
   intro hks
   have hlt:ltP A k h:=(succ_le_lt A C _ _).mp hks
   have hprev:=(timeBoundExact3643 A P k h a b start B).mp hk (lt_le A _ _ hlt)
   apply le_trans A C _ _ _ (hStep k hlt)
   rw [succ_mul A C,←add_assoc A C]
   exact add_mono₂ A P _ _ _ _ hprev (le_refl A C _)
 exact (timeBoundExact3643 A P h h a b start B).mp (expanded_induction A C timeBoundD3643 ρ hb hs h) (le_refl A C _)
#print axioms timeBoundExact3643
#print axioms representedTimeBound3643
end ATG.PAResearch.Z3643
