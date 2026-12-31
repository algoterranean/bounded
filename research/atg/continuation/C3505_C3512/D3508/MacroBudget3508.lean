import MacroPrefix3508
import MacroCost3511
namespace ATG.PAResearch.D3508
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3452 ATG.PAResearch.D3492 ATG.PAResearch.ROOT3511
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem writeBudgetEq3508(cols:A.α):
    writeTrackBudget3508 A P cols=writeBudget3511 A P cols:=by
  unfold writeTrackBudget3508 writeSeekBudget3508 writeBudget3511
  let x:=A.mul (num M 16) cols
  let tail:=A.add (gridEnd3452 A P cols) (num M 2)
  change A.add (A.add (A.add (A.add (num M 16) x) (num M 4)) (num M 32)) tail=A.add (A.add (num M 52) x) tail
  have he:A.add (A.add (A.add (num M 16) x) (num M 4)) (num M 32)=A.add (num M 52) x:=by
    rw [add_assoc A C (num M 16) x (num M 4),add_comm A C x (num M 4),←add_assoc A C (num M 16) (num M 4) x,←numAdd2973 A P 16 4]
    change A.add (A.add (num M 20) x) (num M 32)=A.add (num M 52) x
    rw [add_assoc A C (num M 20) x (num M 32),add_comm A C x (num M 32),←add_assoc A C (num M 20) (num M 32) x,←numAdd2973 A P 20 32]
  rw [he]

include P in
theorem macroCapPlusTwo3508(t i:A.α):
    A.add (macroWriteCap3508 A P t i) (num M 2)=A.add t (preciseMacroCap3511 A P (A.succ i)):=by
  unfold macroWriteCap3508 macroReadCap3508 macroPrepTime3508 preciseMacroCap3511
  rw [writeBudgetEq3508 A P,mul_comm A C (readBudget3492 A P (A.succ i)) (num M 5),mul_comm A C (writeBudget3511 A P (A.succ (A.succ i))) (num M 5)]
  have succEq:∀x:A.α,A.succ x=A.add x (num M 1):=by
    intro x;rw [numSucc2973 A P 0];change _=A.add x (A.succ A.zero);rw [(C).addS,(C).add0]
  -- Rewrite only the successor of the elapsed read endpoint, not the
  -- successor of source columns or gridEnd arithmetic.
  rw [succEq (A.add (A.add t (A.succ (A.add (gridEnd3452 A P (A.succ (A.succ i))) (gridEnd3452 A P (A.succ (A.succ i)))))) (A.mul (num M 5) (readBudget3492 A P (A.succ i))))]
  simp only [add_assoc A C]

include P in
theorem macroCapBound3508(t i T:A.α)(hi:ltP A i T):
    leP A (A.add (macroWriteCap3508 A P t i) (num M 2)) (A.add t (macroCost3511 A P T)):=by
  rw [macroCapPlusTwo3508 A P]
  exact add_mono_left A C _ _ _ (preciseMacroBound3511 A P (A.succ i) T ((succ_le_lt A C _ _).mpr hi))
#print axioms writeBudgetEq3508
#print axioms macroCapPlusTwo3508
#print axioms macroCapBound3508
end ATG.PAResearch.D3508
