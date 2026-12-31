import PromiseSearch3639

namespace ROOT3647
open ROOT3639 G3510 G3446 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVLiteralGrammar ATG.TwoSorted ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms
open ATG.PaperII.BinarySharpSAT1071
open PaperI.ActualDecisionSyntax PaperI.RankFormula PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Actual new last number binder l shifts all intrinsic variables by one.
-- In the flat 15-slot carrier order the submitted w is slot 8, F slot 9;
-- captured physical output a is slot 1.
def submit15 (R : OpenFormula 2) : OpenFormula 15 := openSub ![.var 8,.var 9] R
def captured15 (R : OpenFormula 2) : OpenFormula 15 := openSub ![.var 1,.var 9] R
def schemaGuard (R : OpenFormula 2) : OpenFormula 15 :=
  .and (test15 (subBound (fun _=>.zero) (fun _=>4) markedFormula))
    (.and (test15 (subBound (fun _=>.zero) (fun _=>3) markedFormula)) (submit15 R))
def schemaAtom (R : OpenFormula 2) : OpenFormula 15 :=
  .and (test15 searchLead) (.imp (schemaGuard R)
    (.and (test15 searchReceipt) (.and (test15 outRecord) (captured15 R))))
def SearchR (R : OpenFormula 2) : Form 0 :=
  .some (.some (.some (.some (.some (.all (.all (.some (.some (.some (.some (.some (.some (.some (.some (embedOpen (schemaAtom R))))))))))))))))
theorem submission_env (P : Structure) (x : Env P 15) :
    envSub P x (![.var 8,.var 9] : Sub 2 15) = ![x 8,x 9] := by
  funext i; fin_cases i <;> rfl
theorem capture_env (P : Structure) (x : Env P 15) :
    envSub P x (![.var 1,.var 9] : Sub 2 15) = ![x 1,x 9] := by
  funext i; fin_cases i <;> rfl
theorem schema_exact (P : Structure) (x : Env P 15) (R : OpenFormula 2) :
    Holds P x (embedOpen (schemaAtom R)) ↔
      Holds P x (embedOpen (test15 searchLead)) ∧
      (Holds P x (embedOpen (test15 (subBound (fun _=>.zero) (fun _=>4) markedFormula))) ∧
       (Holds P x (embedOpen (test15 (subBound (fun _=>.zero) (fun _=>3) markedFormula))) ∧
       Holds P ![x 8,x 9] (embedOpen R)) →
       Holds P x (embedOpen (test15 searchReceipt)) ∧
       Holds P x (embedOpen (test15 outRecord)) ∧
       Holds P ![x 1,x 9] (embedOpen R)) := by
  change (_ ∧ (_ ∧ (_ ∧ Holds P x (embedOpen (submit15 R))) → _ ∧ _ ∧ Holds P x (embedOpen (captured15 R)))) ↔ _
  rw [submit15,captured15,openSub_exact,submission_env,openSub_exact,capture_env]
theorem schema_negative_excluded {P : Structure} (HU : UOpen P) (R : OpenFormula 2)
    (h : Holds P Fin.elim0 (SearchR R)) : ¬ Derives [] (.not (SearchR R)) := by
  intro hp
  exact (closed_sound_UOpen3614 HU hp) h
#print axioms submission_env
#print axioms capture_env
#print axioms schema_exact
#print axioms schema_negative_excluded
end
end ROOT3647
