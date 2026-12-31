import FaultKinds3285
import ClosedRun3285
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2621 ATG.PAResearch.L3277
open Arithmetic (feval push)
set_option maxHeartbeats 3000000
attribute [local irreducible] signedCorrect3285 faultD3285
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
-- No restriction to valid codes needed: an invalid code has no signed
-- terminal, giving default fault on any nonzero input in our numeric graph.
def failureSentence3285:DFormula:=
  .all (.all (.imp (dle (.succ .zero) (.var 0))
    (.ex (dand (.neg (.eq (.var 0) .zero)) (substF correctMap3285 faultD3285)))))
def closedFailure3285:DFormula:=substF (fun _=>.zero) failureSentence3285
theorem closedFailureScope3285:FBound2805 0 closedFailure3285:=by
  unfold closedFailure3285
  apply substF_allbound2805
  intro j
  trivial

include P in
theorem failureSentenceExact3285(ρ:A.Env):
    feval A ρ failureSentence3285↔
    ∀e d,leP A (oneA A) d→∃F,F≠A.zero∧
      ¬((NumericTerminal A P true e F d∧NumericSat A P F)∨
        (NumericTerminal A P false e F d∧¬NumericSat A P F)):=by
  rw [←feval_expanded A C]
  unfold failureSentence3285
  change (∀e d,feval E (push d (push e ρ)) (dle (.succ .zero) (.var 0))→
      ∃F,feval E (push F (push d (push e ρ))) (dand _ _))↔_
  have hm(e d F:A.α):Arithmetic.envT E (push F (push d (push e ρ))) correctMap3285=correctEnv3285 A e d F:=by
    funext j;rcases j with _|_|j<;>rfl
  have hf(e d F:A.α):
      feval E (push F (push d (push e ρ))) (substF correctMap3285 faultD3285)↔
      ¬((NumericTerminal A P true e F d∧NumericSat A P F)∨
        (NumericTerminal A P false e F d∧¬NumericSat A P F)):=by
    rw [Arithmetic.substF_eval,hm,feval_expanded A C,faultDExact3285 A P,signedCorrectExact3285 A P]
  apply forall_congr';intro e;apply forall_congr';intro d
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply exists_congr;intro F
  rw [Arithmetic.dand_eval]
  exact and_congr Iff.rfl (hf e d F)

include P in
theorem failureEquivalent3285(ρ:A.Env):feval A ρ failureSentence3285↔¬feval A ρ PA_TDec:=by
  classical
  rw [failureSentenceExact3285 A P,runEquivalent3285 A P,runCorrectExact3285 A P]
  push_neg
  rfl

include P in
theorem closedFailureEquivalent3285(ρ:A.Env):feval A ρ closedFailure3285↔¬feval A ρ PA_TDec:=by
  unfold closedFailure3285
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT A ρ (fun _=>.zero)=fun _=>A.zero:=by funext j;rfl
  rw [hm,failureEquivalent3285 A P,actual_named_PA_nonzero A P (fun _=>A.zero),actual_named_PA_nonzero A P ρ]

#print axioms closedFailureScope3285
#print axioms failureSentenceExact3285
#print axioms failureEquivalent3285
#print axioms closedFailureEquivalent3285
end ATG.PAResearch.L3285
