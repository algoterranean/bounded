import FunctionalD3277
import RunDelta3277
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2621 ATG.PAResearch.L3277
open Arithmetic (feval push)
set_option maxHeartbeats 3000000
attribute [local irreducible] runGraph3277 satScanD
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
-- Free [e,d,F]. Use direct literal output pins, no additional witness search.
def pinnedSatMap3285(v:Bool):TS
  | 0=>if v then .succ .zero else .zero
  | _=>.var 2
def pinnedRunMap3285(v:Bool):TS
  | 0=>if v then twoT else .succ .zero
  | 1=>.var 0
  | 2=>.var 2
  | _=>.var 1
def pinnedSat3285(v:Bool):DFormula:=substF (pinnedSatMap3285 v) satScanD
def pinnedRun3285(v:Bool):DFormula:=substF (pinnedRunMap3285 v) runGraph3277
def correctEnv3285(e d F:A.α):A.Env
  | 0=>e | 1=>d | _=>F
def signedCorrect3285:DFormula:=
  dor (dand (pinnedRun3285 true) (pinnedSat3285 true))
      (dand (pinnedRun3285 false) (pinnedSat3285 false))

include P in
theorem pinnedSatExact3285(v:Bool)(e d F:A.α):
    feval A (correctEnv3285 A e d F) (pinnedSat3285 v)↔
    if v then NumericSat A P F else ¬NumericSat A P F:=by
  rw [←feval_expanded A C]
  unfold pinnedSat3285
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (correctEnv3285 A e d F) (pinnedSatMap3285 v)=
    push (if v then oneA A else A.zero) (fun _=>F):=by
    funext j;cases j<;>cases v<;>rfl
  rw [hm]
  refine (satScanD_eval A P F (if v then oneA A else A.zero)).trans ?_
  cases v
  · change BoolRel A A.zero _↔¬_
    constructor
    · rintro (⟨_,h⟩|⟨h,_⟩)
      · exact False.elim ((C).noZero _ h.symm)
      · exact h
    · intro h;exact Or.inr ⟨h,rfl⟩
  · change BoolRel A (oneA A) _↔_
    exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

include P in
theorem pinnedRunExact3285(v:Bool)(e d F:A.α):
    feval A (correctEnv3285 A e d F) (pinnedRun3285 v)↔NumericTerminal A P v e F d:=by
  unfold pinnedRun3285
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT A (correctEnv3285 A e d F) (pinnedRunMap3285 v)=
    runEnv3277 A (if v then twoA A else oneA A) e F d:=by
    funext j;rcases j with _|_|_|j<;>cases v<;>rfl
  rw [hm]
  cases v
  · exact exactRunNo3277 A P e F d
  · exact exactRunYes3277 A P e F d

include P in
theorem signedCorrectExact3285(e d F:A.α):
    feval A (correctEnv3285 A e d F) signedCorrect3285↔
    (NumericTerminal A P true e F d∧NumericSat A P F)∨
    (NumericTerminal A P false e F d∧¬NumericSat A P F):=by
  unfold signedCorrect3285
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
    pinnedRunExact3285 A P,pinnedRunExact3285 A P,pinnedSatExact3285 A P,pinnedSatExact3285 A P]
  rfl

#print axioms pinnedSatExact3285
#print axioms pinnedRunExact3285
#print axioms signedCorrectExact3285
end ATG.PAResearch.L3285
