import PhaseD3101
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def phaseGraph3101(p s h row r0 h0 base0 p0 d1 d2:A.α):Prop:=
  (row=r0∧h=h0∧s=base0∧p=p0)∨
  (row=A.succ r0∧h=A.succ h0∧s=A.add base0 d1∧p=p0)∨
  (row=A.succ (A.succ r0)∧h=A.succ (A.succ h0)∧s=A.add base0 d2∧p=p0)
def phaseAppMap3101(p s h row r0 h0 base0 p0 d1 d2:PATerm):TS
  | 0=>p
  | 1=>s
  | 2=>h
  | 3=>row
  | 4=>r0
  | 5=>h0
  | 6=>base0
  | 7=>p0
  | 8=>d1
  | _=>d2
def phaseApp3101(p s h row r0 h0 base0 p0 d1 d2:PATerm):DFormula:=
  substF (phaseAppMap3101 p s h row r0 h0 base0 p0 d1 d2) threePhaseD3101
include P in
theorem phaseAppExact3101(ρ:A.Env)(p s h row r0 h0 base0 p0 d1 d2:PATerm):
    feval E ρ (phaseApp3101 p s h row r0 h0 base0 p0 d1 d2)↔
      phaseGraph3101 A (Arithmetic.teval E ρ p) (Arithmetic.teval E ρ s) (Arithmetic.teval E ρ h)
        (Arithmetic.teval E ρ row) (Arithmetic.teval E ρ r0) (Arithmetic.teval E ρ h0) (Arithmetic.teval E ρ base0)
        (Arithmetic.teval E ρ p0) (Arithmetic.teval E ρ d1) (Arithmetic.teval E ρ d2):=by
  unfold phaseApp3101
  rw [Arithmetic.substF_eval,threePhaseExact3101 A P]
  rfl

-- Graph of full unary literal physical row, half-open interval:
-- same descriptor as L3077 LiteralFrames, excluding the final shared
-- row. Free [p,s,h,row,r0,j,a,clauseBase,literalBase,rewState].
-- The supplied base/rewind state values subsequently follow from
-- old prefix hit, actual sign polarity and assignment truth.
def literalPhaseEnv3101(p s h row r0 j a cb lb rs:A.α):A.Env:=
  Arithmetic.push p (Arithmetic.push s (Arithmetic.push h (Arithmetic.push row
    (Arithmetic.push r0 (Arithmetic.push j (Arithmetic.push a (Arithmetic.push cb (Arithmetic.push lb (fun _=>rs)))))))))
def strokePhaseD3101:DFormula:=
  .ex (dand (dle (.var 0) (.var 7))
    (phaseApp3101 (.var 1) (.var 2) (.var 3) (.var 4)
      (.add (.add (.var 5) (nTerm3101 3)) (.mul (nTerm3101 3) (.var 0)))
      (.add (.add (.succ (.var 6)) (nTerm3101 3)) (.mul (nTerm3101 3) (.var 0)))
      (.var 9) (.var 0) (nTerm3101 2) (nTerm3101 5)))
def rewindPhaseD3101:DFormula:=
  .ex (dand (.eq (.add (.var 0) (.var 1)) (.var 7))
    (dand (.eq (.var 4) (.add (.add (.add (.add (.var 5) (nTerm3101 3))
      (.mul (nTerm3101 3) (.succ (.var 7)))) (nTerm3101 3)) (.var 0)))
      (dand (.eq (.var 3) (.add (.add (.add (.succ (.var 6)) (nTerm3101 3))
        (.mul (nTerm3101 3) (.succ (.var 7)))) (nTerm3101 3))) (.eq (.var 2) (.var 10)))))
def literalPhaseD3101:DFormula:=
  dor (phaseApp3101 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 5)) (.var 7) .zero (nTerm3101 1) (nTerm3101 4))
  (dor strokePhaseD3101
    (dor (phaseApp3101 (.var 0) (.var 1) (.var 2) (.var 3)
      (.add (.add (.var 4) (nTerm3101 3)) (.mul (nTerm3101 3) (.succ (.var 6))))
      (.add (.add (.succ (.var 5)) (nTerm3101 3)) (.mul (nTerm3101 3) (.succ (.var 6))))
      (.var 8) (.succ (.var 6)) (nTerm3101 2) (nTerm3101 5))
      rewindPhaseD3101))
def literalPhaseRel3101(p s h row r0 j a cb lb rs:A.α):Prop:=
  let S:=A.add r0 (num M 3)
  let J:=A.add (A.succ j) (num M 3)
  let E0:=A.add S (A.mul (num M 3) (A.succ a))
  let H0:=A.add J (A.mul (num M 3) (A.succ a))
  phaseGraph3101 A p s h row r0 (A.succ j) cb A.zero (num M 1) (num M 4)∨
  (∃k,leP A k a∧phaseGraph3101 A p s h row (A.add S (A.mul (num M 3) k))
    (A.add J (A.mul (num M 3) k)) lb k (num M 2) (num M 5))∨
  phaseGraph3101 A p s h row E0 H0 lb (A.succ a) (num M 2) (num M 5)∨
  (∃k,A.add k p=a∧row=A.add (A.add E0 (num M 3)) k∧h=A.add H0 (num M 3)∧s=rs)

include P in
theorem literalPhaseExact3101(p s h row r0 j a cb lb rs:A.α):
    feval E (literalPhaseEnv3101 A p s h row r0 j a cb lb rs) literalPhaseD3101↔
      literalPhaseRel3101 A P p s h row r0 j a cb lb rs:=by
  unfold literalPhaseD3101 literalPhaseRel3101
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,phaseAppExact3101 A P,phaseAppExact3101 A P,
    nTermEval3101 A P,nTermEval3101 A P,nTermEval3101 A P,nTermEval3101 A P]
  have hthree:A.succ (A.succ (A.succ A.zero))=num M 3:=by
    rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
    rfl
  apply or_congr Iff.rfl
  apply or_congr
  · unfold strokePhaseD3101
    change (∃k,feval E (Arithmetic.push k (literalPhaseEnv3101 A p s h row r0 j a cb lb rs)) (dand _ _))↔_
    apply exists_congr;intro k
    rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,phaseAppExact3101 A P,nTermEval3101 A P,nTermEval3101 A P]
    change (leP A k a∧phaseGraph3101 A p s h row
      (A.add (A.add r0 (A.succ (A.succ (A.succ A.zero)))) (A.mul (A.succ (A.succ (A.succ A.zero))) k))
      (A.add (A.add (A.succ j) (A.succ (A.succ (A.succ A.zero)))) (A.mul (A.succ (A.succ (A.succ A.zero))) k))
      lb k (num M 2) (num M 5))↔_
    rw [hthree]
  · apply or_congr
    · change phaseGraph3101 A p s h row
        (A.add (A.add r0 (A.succ (A.succ (A.succ A.zero)))) (A.mul (A.succ (A.succ (A.succ A.zero))) (A.succ a)))
        (A.add (A.add (A.succ j) (A.succ (A.succ (A.succ A.zero)))) (A.mul (A.succ (A.succ (A.succ A.zero))) (A.succ a)))
        lb (A.succ a) (num M 2) (num M 5)↔_
      rw [hthree]
    unfold rewindPhaseD3101
    change (∃k,feval E (Arithmetic.push k (literalPhaseEnv3101 A p s h row r0 j a cb lb rs)) (dand _ _))↔_
    apply exists_congr;intro k
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
    change (A.add k p=a∧row=A.add (A.add (A.add (A.add r0 (A.succ (A.succ (A.succ A.zero)))) (A.mul (A.succ (A.succ (A.succ A.zero))) (A.succ a))) (A.succ (A.succ (A.succ A.zero)))) k∧
      h=A.add (A.add (A.add (A.succ j) (A.succ (A.succ (A.succ A.zero)))) (A.mul (A.succ (A.succ (A.succ A.zero))) (A.succ a))) (A.succ (A.succ (A.succ A.zero)))∧s=rs)↔_
    rw [hthree]

#print axioms phaseAppExact3101
#print axioms literalPhaseExact3101
end ATG.PAResearch.L2781
