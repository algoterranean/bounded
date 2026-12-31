import PromiseForm3629
namespace R3637
open R3629 G3510 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Full totality on EVERY marked raw input, even when neither
submitted pair witness verifies. Same actual physical receipt. -/
def fullPairAtom (R0 R1 : OpenFormula 2) : OpenFormula 14 :=
  .and (promiseAtom R0 R1) (.imp (test14 sepMarked)
    (.or (test14 (sepReceipt false)) (test14 (sepReceipt true))))

/-- Ordinary NP decision, with a genuine YES witness or actual NO
and exclusion of the submitted witness. [w,F] verifier. -/
def answer14 (R : OpenFormula 2) : OpenFormula 14 := openSub ![.var 0,.var 8] R

def fullNPAtom (R : OpenFormula 2) : OpenFormula 14 :=
  .and (test14 sepLead) (.imp (test14 sepMarked)
    (.or (.and (test14 (sepReceipt true)) (answer14 R))
         (.and (test14 (sepReceipt false)) (.not (label14 R)))))

def closeGame3637 (p : OpenFormula 14) : Form 0 :=
  .some (.some (.some (.some (.some (.all (.all (.some (.some (.some (.some (.some (.some (.some (embedOpen p))))))))))))))

def FullPairSep (R0 R1 : OpenFormula 2) : Form 0 := closeGame3637 (fullPairAtom R0 R1)
def FullNPDecision (R : OpenFormula 2) : Form 0 := closeGame3637 (fullNPAtom R)

theorem fullPair_exact (P : Structure) (x : Env P 14) (R0 R1 : OpenFormula 2) :
    Holds P x (embedOpen (fullPairAtom R0 R1)) ↔
      Holds P x (embedOpen (promiseAtom R0 R1)) ∧
      (Holds P x (embedOpen (test14 sepMarked)) →
       Holds P x (embedOpen (test14 (sepReceipt false))) ∨
       Holds P x (embedOpen (test14 (sepReceipt true)))) := Iff.rfl

theorem fullNP_exact (P : Structure) (x : Env P 14) (R : OpenFormula 2) :
    Holds P x (embedOpen (fullNPAtom R)) ↔
      Holds P x (embedOpen (test14 sepLead)) ∧
      (Holds P x (embedOpen (test14 sepMarked)) →
        (Holds P x (embedOpen (test14 (sepReceipt true))) ∧ Holds P ![x 0,x 8] (embedOpen R)) ∨
        (Holds P x (embedOpen (test14 (sepReceipt false))) ∧ ¬ Holds P ![x 7,x 8] (embedOpen R))) := by
  have ha : envSub P x (![.var 0,.var 8] : Sub 2 14) = ![x 0,x 8] := by
    funext i; fin_cases i <;> rfl
  have hw : envSub P x (![.var 7,.var 8] : Sub 2 14) = ![x 7,x 8] := by
    funext i; fin_cases i <;> rfl
  change (_ ∧ (_ → (_ ∧ Holds P x (embedOpen (answer14 R))) ∨
    (_ ∧ ¬ Holds P x (embedOpen (label14 R))))) ↔ _
  rw [answer14,openSub_exact,ha,label14,openSub_exact,hw]

theorem fullPair_bare_negative {P : Structure} (HU : UOpen P) (R0 R1 : OpenFormula 2)
    (hm : Holds P Fin.elim0 (FullPairSep R0 R1)) : ¬ Derives [] (.not (FullPairSep R0 R1)) := by
  intro h
  exact (closed_sound_UOpen3614 HU h) hm

theorem fullNP_bare_negative {P : Structure} (HU : UOpen P) (R : OpenFormula 2)
    (hm : Holds P Fin.elim0 (FullNPDecision R)) : ¬ Derives [] (.not (FullNPDecision R)) := by
  intro h
  exact (closed_sound_UOpen3614 HU h) hm

#print axioms fullPair_exact
#print axioms fullNP_exact
#print axioms fullPair_bare_negative
#print axioms fullNP_bare_negative
end
end R3637
