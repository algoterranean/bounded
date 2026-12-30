import RawTokenD3101
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Phase descriptor [p,s,h,row,initialRow,inputRaw,name,clauseState,
-- literalState,rewindState] with physical origin state supplied as a
-- numeric parameter. All state arithmetic is the original 7-wide table.
def phaseRow3101(r h s p:PATerm):DFormula:=
  dand (.eq (.var 3) r) (dand (.eq (.var 2) h) (dand (.eq (.var 1) s) (.eq (.var 0) p)))
def tokenRow3101(r h s p:PATerm)(phase:Nat):DFormula:=
  phaseRow3101 (.add r (nTerm3101 phase)) (.add h (nTerm3101 phase)) s p
def row3Term3101:PATerm:=.add (.var 4) (nTerm3101 3)
def head3Term3101:PATerm:=.add (.succ (.var 5)) (nTerm3101 3)
def endRowTerm3101:PATerm:=.add row3Term3101 (.mul (nTerm3101 3) (.succ (.var 6)))
def endHeadTerm3101:PATerm:=.add head3Term3101 (.mul (nTerm3101 3) (.succ (.var 6)))

-- Exact literal local parser row descriptor, half-open run. At the
-- endpoint, the next segment supplies its opening frame (clause bit
-- update and chronology must agree there). The sign token third bit
-- does not affect the second-phase state: its first two bits are 01.
def signRowsD3101:DFormula:=
  dor (tokenRow3101 (.var 4) (.succ (.var 5)) (.var 7) .zero 0)
    (dor (tokenRow3101 (.var 4) (.succ (.var 5)) (.add (.var 7) (nTerm3101 1)) .zero 1)
      (tokenRow3101 (.var 4) (.succ (.var 5)) (.add (.var 7) (nTerm3101 4)) .zero 2))
-- A generic row selector for a consecutive three-step phase list.
-- Free [p,s,h,row,initialRow,initialHead,baseState,workHead,
-- firstOffset,secondOffset]. All ten parameters are internal.
def threePhaseD3101:DFormula:=
  dor (tokenRow3101 (.var 4) (.var 5) (.var 6) (.var 7) 0)
    (dor (tokenRow3101 (.var 4) (.var 5) (.add (.var 6) (.var 8)) (.var 7) 1)
         (tokenRow3101 (.var 4) (.var 5) (.add (.var 6) (.var 9)) (.var 7) 2))

include P in
theorem phaseRowExact3101(ρ:A.Env)(r h s p:PATerm):
    feval E ρ (phaseRow3101 r h s p)↔
      ρ 3=Arithmetic.teval E ρ r∧ρ 2=Arithmetic.teval E ρ h∧ρ 1=Arithmetic.teval E ρ s∧ρ 0=Arithmetic.teval E ρ p:=by
  unfold phaseRow3101
  simp only [Arithmetic.dand_eval]
  rfl

include P in
theorem tokenRowExact3101(ρ:A.Env)(r h s p:PATerm)(k:Nat):
    feval E ρ (tokenRow3101 r h s p k)↔
      ρ 3=A.add (Arithmetic.teval E ρ r) (num M k)∧
      ρ 2=A.add (Arithmetic.teval E ρ h) (num M k)∧
      ρ 1=Arithmetic.teval E ρ s∧ρ 0=Arithmetic.teval E ρ p:=by
  unfold tokenRow3101
  rw [phaseRowExact3101 A P]
  change (ρ 3=A.add (Arithmetic.teval E ρ r) (Arithmetic.teval E ρ (nTerm3101 k))∧
      ρ 2=A.add (Arithmetic.teval E ρ h) (Arithmetic.teval E ρ (nTerm3101 k))∧ρ 1=Arithmetic.teval E ρ s∧ρ 0=Arithmetic.teval E ρ p)↔_
  rw [nTermEval3101 A P]

include P in
theorem threePhaseExact3101(ρ:A.Env):
    feval E ρ threePhaseD3101↔
      (ρ 3=ρ 4∧ρ 2=ρ 5∧ρ 1=ρ 6∧ρ 0=ρ 7)∨
      (ρ 3=A.succ (ρ 4)∧ρ 2=A.succ (ρ 5)∧ρ 1=A.add (ρ 6) (ρ 8)∧ρ 0=ρ 7)∨
      (ρ 3=A.succ (A.succ (ρ 4))∧ρ 2=A.succ (A.succ (ρ 5))∧ρ 1=A.add (ρ 6) (ρ 9)∧ρ 0=ρ 7):=by
  unfold threePhaseD3101
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,tokenRowExact3101 A P,tokenRowExact3101 A P,tokenRowExact3101 A P]
  change (ρ 3=A.add (ρ 4) (num M 0)∧ρ 2=A.add (ρ 5) (num M 0)∧ρ 1=ρ 6∧ρ 0=ρ 7)∨
    (ρ 3=A.add (ρ 4) (num M 1)∧ρ 2=A.add (ρ 5) (num M 1)∧ρ 1=A.add (ρ 6) (ρ 8)∧ρ 0=ρ 7)∨
    (ρ 3=A.add (ρ 4) (num M 2)∧ρ 2=A.add (ρ 5) (num M 2)∧ρ 1=A.add (ρ 6) (ρ 9)∧ρ 0=ρ 7)↔_
  rw [show num M 0=A.zero from rfl,show num M 1=A.succ A.zero from numSucc2973 A P 0,
    show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P]
  simp only [(C).addS,(C).add0]

#print axioms phaseRowExact3101
#print axioms tokenRowExact3101
#print axioms threePhaseExact3101
end ATG.PAResearch.L2781
