import GameShape3542
import BoundaryPIND3614
namespace R3629
open G3510 G3446 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVLiteralGrammar ATG.TwoSorted ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms
open ATG.PaperII.BinarySharpSAT1071
open PaperI.ActualDecisionSyntax PaperI.RankFormula PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The same literal historical static legality and positive degree guards. -/
def sepLead : Formula := .and (.le .one (.var 6))
  (subBound (fun i=>if i=0 then .var 5 else .var 4)
    (fun i=>if i=0 then 6 else 5) (staticFormula .decision))

/-- Historical physical signed first terminal and clipped clock, NO SAT Val. -/
def sepReceipt (b : Bool) : Formula :=
  subBound (fun i=>if i<4 then .var i else .var 6)
    (fun i=>if i<5 then i else 6)
    (.and (subBound cNum (fun _=>1) clockFormula)
      (subBound rNum rStr (PaperI.TerminalFormula.firstRecord b)))

def sepMarked : Formula := subBound (fun _=>.zero) (fun _=>4) markedFormula

def test14 (p : Formula) : OpenFormula 14 := normTester maps14.1 maps14.2 p

def label14 (p : OpenFormula 2) : OpenFormula 14 := openSub ![.var 7,.var 8] p

/-- Fixed supplied literal verifier formulas R0,R1 have environment [w,F].
A guard failure does NOT request any trace. -/
def promiseAtom (R0 R1 : OpenFormula 2) : OpenFormula 14 := .and (test14 sepLead)
  (.and (.imp (.and (test14 sepMarked) (label14 R0)) (test14 (sepReceipt false)))
        (.imp (.and (test14 sepMarked) (label14 R1)) (test14 (sepReceipt true))))

def PromiseSep (R0 R1 : OpenFormula 2) : Form 0 :=
  .some (.some (.some (.some (.some (.all (.all (.some (.some (.some (.some (.some (.some (.some (embedOpen (promiseAtom R0 R1)))))))))))))))

theorem atom_exact (P : Structure) (x : Env P 14) (R0 R1 : OpenFormula 2) :
    Holds P x (embedOpen (promiseAtom R0 R1)) ↔
      Holds P x (embedOpen (test14 sepLead)) ∧
      (Holds P x (embedOpen (test14 sepMarked)) ∧ Holds P ![x 7,x 8] (embedOpen R0) →
        Holds P x (embedOpen (test14 (sepReceipt false)))) ∧
      (Holds P x (embedOpen (test14 sepMarked)) ∧ Holds P ![x 7,x 8] (embedOpen R1) →
        Holds P x (embedOpen (test14 (sepReceipt true)))) := by
  have h : envSub P x (![.var 7,.var 8] : Sub 2 14) = ![x 7,x 8] := by
    funext i; fin_cases i <;> rfl
  change (_ ∧ (_ ∧ Holds P x (embedOpen (label14 R0)) → _) ∧ (_ ∧ Holds P x (embedOpen (label14 R1)) → _)) ↔ _
  rw [label14,openSub_exact,h,label14,openSub_exact,h]

-- No representation theorem for an arbitrary externally supplied verifier
-- is assumed: the sentence is literal for any actual formed R0,R1.
theorem bare_negative_excluded {P : Structure} (HU : UOpen P) (R0 R1 : OpenFormula 2)
    (hm : Holds P Fin.elim0 (PromiseSep R0 R1)) : ¬ Derives [] (.not (PromiseSep R0 R1)) := by
  intro h
  have hh := closed_sound_UOpen3614 HU h
  exact hh hm

#print axioms atom_exact
#print axioms bare_negative_excluded
end
end R3629
