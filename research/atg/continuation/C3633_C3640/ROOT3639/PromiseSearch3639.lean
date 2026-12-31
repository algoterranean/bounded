import PromiseForm3629
import PaperIHardOutputRecord

namespace ROOT3639
open G3510 G3446 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVLiteralGrammar ATG.TwoSorted ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms
open ATG.PaperII.BinarySharpSAT1071
open PaperI.ActualDecisionSyntax PaperI.RankFormula PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def maps15 : Map 15 × Map 15 := nBindPair maps14
def shiftN : Nat → NTerm := fun i => .var (i+1)
def searchLead : Formula := subBound shiftN id (.and (.le .one (.var 6))
  (subBound (fun i=>if i=0 then .var 5 else .var 4)
    (fun i=>if i=0 then 6 else 5) (staticFormula .search)))
def yesRecord : Formula :=
  .and (validNativeTraceFormula .search)
    (.and ((PaperI.NativeFormula.and (lt zero dynT)
      (all dynT fun i=>imp (lt i dynT)
        (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit (dynState .search i dynQ) 1))
          (PaperI.NativeFormula.not (bit (dynState .search i (succ dynQ)) 1))))) 0)
      ((bit (dynState .search dynT dynQ) 1) 0))
def searchReceipt : Formula :=
  subBound shiftN id (subBound (fun i=>if i<4 then .var i else .var 6)
    (fun i=>if i<5 then i else 6)
    (.and (subBound cNum (fun _=>1) clockFormula) (subBound rNum rStr yesRecord)))
def valSubmit : Formula := subBound (fun _=>.zero) (fun i=>if i=0 then 4 else 3) ordinaryRawVerifierFormula
def valOut : Formula := subBound (fun _=>.zero) (fun i=>if i=0 then 4 else 0) ordinaryRawVerifierFormula
def outRecord : Formula := subBound
  (fun i => if i=0 then .var 3 else if i=1 then .var 2 else if i=2 then .var 1 else if i=3 then .var 4 else .var 0)
  (fun i => if i=0 then 6 else if i=1 then 2 else if i=2 then 4 else 0)
  PaperI.HardNative.outputRecord
def test15 (p : Formula) : OpenFormula 15 := normTester maps15.1 maps15.2 p
def searchGuard : OpenFormula 15 := test15 (.and (subBound (fun _=>.zero) (fun _=>4) markedFormula) valSubmit)
def promiseAtom : OpenFormula 15 := .and (test15 searchLead)
  (.imp searchGuard (.and (test15 searchReceipt) (.and (test15 outRecord) (test15 valOut))))
def PromiseSearch : Form 0 :=
  .some (.some (.some (.some (.some (.all (.all (.some (.some (.some (.some (.some (.some (.some (.some (embedOpen promiseAtom)))))))))))))))
theorem map15_simple : simpleMap maps15.1 ∧ simpleMap maps15.2 := simplePairN maps14_simple
theorem atom_exact (P : Structure) (x : Env P 15) :
    Holds P x (embedOpen promiseAtom) ↔
      Holds P x (embedOpen (test15 searchLead)) ∧
      (Holds P x (embedOpen searchGuard) →
        Holds P x (embedOpen (test15 searchReceipt)) ∧
        Holds P x (embedOpen (test15 outRecord)) ∧
        Holds P x (embedOpen (test15 valOut))) := Iff.rfl
theorem bare_negative_excluded {P : Structure} (HU : UOpen P)
    (hm : Holds P Fin.elim0 PromiseSearch) : ¬ Derives [] (.not PromiseSearch) := by
  intro h
  exact (closed_sound_UOpen3614 HU h) hm
#print axioms map15_simple
#print axioms atom_exact
#print axioms bare_negative_excluded
end
end ROOT3639
