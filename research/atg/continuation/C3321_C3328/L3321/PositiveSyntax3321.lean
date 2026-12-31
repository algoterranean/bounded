import FixedCodeProof3293
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3285
open Arithmetic (feval)
set_option maxHeartbeats 3000000
attribute [local irreducible] pinnedRun3285 pinnedSat3285
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def posMap3321:TS
  | 0=>.var 2 | 1=>.var 1 | _=>.var 0
-- Free e; degree and actual marked input internal.
def positiveFastD3321:DFormula:=
  .ex (dand (dle (.succ .zero) (.var 0)) (.all (.imp
    (dand (.neg (.eq (.var 0) .zero)) (substF posMap3321 (pinnedSat3285 true)))
    (substF posMap3321 (pinnedRun3285 true)))))
include P in
theorem positiveFastDExact3321(e:A.α):
    feval A (fun _=>e) positiveFastD3321↔
      ∃h,leP A (oneA A) h∧∀F,F≠A.zero→NumericSat A P F→NumericTerminal A P true e F h:=by
  unfold positiveFastD3321
  change (∃h,feval A (Arithmetic.push h (fun _=>e)) (dand _ _))↔_
  apply exists_congr;intro h
  rw [Arithmetic.dand_eval]
  have hd:feval A (Arithmetic.push h (fun _=>e)) (dle (.succ .zero) (.var 0))↔leP A (oneA A) h:=by
    rw [←feval_expanded A C,Arithmetic.dle_eval _ (expanded_base A C)]
    rfl
  rw [hd]
  apply and_congr Iff.rfl
  change (∀F,feval A (Arithmetic.push F (Arithmetic.push h (fun _=>e))) (dand _ _)→
      feval A (Arithmetic.push F (Arithmetic.push h (fun _=>e))) (substF posMap3321 (pinnedRun3285 true)))↔_
  have hm(F:A.α):Arithmetic.envT A (Arithmetic.push F (Arithmetic.push h (fun _=>e))) posMap3321=correctEnv3285 A e h F:=by
    funext i;rcases i with _|_|i<;>rfl
  apply forall_congr';intro F
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,hm,pinnedSatExact3285 A P,pinnedRunExact3285 A P]
  change (F≠A.zero∧NumericSat A P F→_)↔_
  tauto
#print axioms positiveFastDExact3321
end ATG.PAResearch.L3321
