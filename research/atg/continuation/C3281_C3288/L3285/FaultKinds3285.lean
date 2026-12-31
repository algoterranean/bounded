import FixedOutput3285
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2621 ATG.PAResearch.L3277
open Arithmetic (feval)
set_option maxHeartbeats 3000000
attribute [local irreducible] runGraph3277 satScanD pinnedRun3285 pinnedSat3285
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def timeoutMap3285:TS
  | 0=>.zero | 1=>.var 0 | 2=>.var 2 | _=>.var 1
def timeoutD3285:DFormula:=substF timeoutMap3285 runGraph3277
def wrongYesD3285:DFormula:=dand (pinnedRun3285 true) (pinnedSat3285 false)
def wrongNoD3285:DFormula:=dand (pinnedRun3285 false) (pinnedSat3285 true)
def faultD3285:DFormula:=dor timeoutD3285 (dor wrongYesD3285 wrongNoD3285)

include P in
theorem timeoutDExact3285(e d F:A.α):
    feval A (correctEnv3285 A e d F) timeoutD3285↔
      (¬NumericTerminal A P false e F d∧¬NumericTerminal A P true e F d):=by
  unfold timeoutD3285
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT A (correctEnv3285 A e d F) timeoutMap3285=runEnv3277 A A.zero e F d:=by
    funext j;rcases j with _|_|_|j<;>rfl
  rw [hm,runGraphExact3277 A P]
  constructor
  · rintro (⟨_,hn,hy⟩|⟨he,_⟩|⟨he,_⟩)
    · exact ⟨hn,hy⟩
    · exact False.elim ((C).noZero _ he.symm)
    · exact False.elim ((C).noZero _ he.symm)
  · intro h;exact Or.inl ⟨rfl,h.1,h.2⟩

include P in
theorem faultDExact3285(e d F:A.α):
    feval A (correctEnv3285 A e d F) faultD3285↔
    ¬feval A (correctEnv3285 A e d F) signedCorrect3285:=by
  unfold faultD3285 wrongYesD3285 wrongNoD3285
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      timeoutDExact3285 A P,pinnedRunExact3285 A P,pinnedRunExact3285 A P,pinnedSatExact3285 A P,pinnedSatExact3285 A P,
      signedCorrectExact3285 A P]
  have hdis:=terminalDisjoint3277 A P e F d
  change ((¬NumericTerminal A P false e F d∧¬NumericTerminal A P true e F d)∨
      (NumericTerminal A P true e F d∧¬NumericSat A P F)∨
      (NumericTerminal A P false e F d∧NumericSat A P F))↔_
  tauto

include P in
theorem physicalFaultExact3285(e d F:A.α)(he:NumericValid A P e)(hf:F≠A.zero):
    feval A (correctEnv3285 A e d F) faultD3285↔
      PhysicalTimeout3277 A P e F d∨
      (NumericTerminal A P true e F d∧¬NumericSat A P F)∨
      (NumericTerminal A P false e F d∧NumericSat A P F):=by
  unfold faultD3285 wrongYesD3285 wrongNoD3285
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      timeoutDExact3285 A P,pinnedRunExact3285 A P,pinnedRunExact3285 A P,pinnedSatExact3285 A P,pinnedSatExact3285 A P,
      physicalTimeoutExact3277 A P e F d he hf]
  rfl

#print axioms timeoutDExact3285
#print axioms faultDExact3285
#print axioms physicalFaultExact3285
end ATG.PAResearch.L3285
