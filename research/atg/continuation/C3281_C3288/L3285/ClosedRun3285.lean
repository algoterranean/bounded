import FixedOutput3285
import ClosedSyntax2805
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2621 ATG.PAResearch.L3277
open Arithmetic (feval push)
set_option maxHeartbeats 3000000
attribute [local irreducible] signedCorrect3285
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
def correctMap3285:TS
  | 0=>.var 2 | 1=>.var 1 | _=>.var 0
def runCorrect3285:DFormula:=
  .ex (.ex (dand (dle (.succ .zero) (.var 0))
    (.all (.imp (.neg (.eq (.var 0) .zero)) (substF correctMap3285 signedCorrect3285)))))
def closedRun3285:DFormula:=substF (fun _=>.zero) runCorrect3285

theorem closedRunScope3285:FBound2805 0 closedRun3285:=by
  unfold closedRun3285
  apply substF_allbound2805
  intro j
  trivial

include P in
theorem runCorrectExact3285(ρ:A.Env):
    feval A ρ runCorrect3285↔
    ∃e d,leP A (oneA A) d∧∀F,F≠A.zero→
      ((NumericTerminal A P true e F d∧NumericSat A P F)∨
        (NumericTerminal A P false e F d∧¬NumericSat A P F)):=by
  rw [←feval_expanded A C]
  unfold runCorrect3285
  change (∃e d,feval E (push d (push e ρ)) (dand _ _))↔_
  have hm(e d F:A.α):Arithmetic.envT E (push F (push d (push e ρ))) correctMap3285=correctEnv3285 A e d F:=by
    funext j;rcases j with _|_|j<;>rfl
  have hrow(e d F:A.α):
      feval E (push F (push d (push e ρ))) (substF correctMap3285 signedCorrect3285)↔
      ((NumericTerminal A P true e F d∧NumericSat A P F)∨
        (NumericTerminal A P false e F d∧¬NumericSat A P F)):=by
    rw [Arithmetic.substF_eval,hm,feval_expanded A C,signedCorrectExact3285 A P]
  apply exists_congr;intro e;apply exists_congr;intro d
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
  change (leP A (oneA A) d∧∀F,F≠A.zero→feval E (push F (push d (push e ρ))) (substF correctMap3285 signedCorrect3285))↔_
  exact and_congr Iff.rfl (forall_congr' fun F=>imp_congr Iff.rfl (hrow e d F))

include P in
theorem runEquivalent3285(ρ:A.Env):feval A ρ PA_TDec↔feval A ρ runCorrect3285:=by
  rw [runCorrectExact3285 A P,actual_named_PA_nonzero A P]
  simp only [←numeric_valid_exact A P,←numeric_terminal_exact A P,←numeric_sat_exact A P]
  constructor
  · rintro ⟨e,d,hd,_,h⟩;exact ⟨e,d,hd,h⟩
  · rintro ⟨e,d,hd,h⟩
    have h1:oneA A≠A.zero:=(C).noZero _
    have hv:NumericValid A P e:=by
      rcases h (oneA A) h1 with ⟨hy,_⟩|⟨hn,_⟩
      · exact numeric_terminal_implies_valid A P true e (oneA A) d hy
      · exact numeric_terminal_implies_valid A P false e (oneA A) d hn
    exact ⟨e,d,hd,hv,h⟩

include P in
theorem closedRunEquivalent3285(ρ:A.Env):feval A ρ PA_TDec↔feval A ρ closedRun3285:=by
  unfold closedRun3285
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT A ρ (fun _=>.zero)=fun _=>A.zero:=by funext j;rfl
  rw [hm,←runEquivalent3285 A P,actual_named_PA_nonzero A P ρ,actual_named_PA_nonzero A P (fun _=>A.zero)]

#print axioms closedRunScope3285
#print axioms runCorrectExact3285
#print axioms runEquivalent3285
#print axioms closedRunEquivalent3285
end ATG.PAResearch.L3285
