import PaperIIPCMRecordInputSymbol
import PaperIIPCMRecordScannedCell
import PaperIIPCMGateWord
import PaperIIPCMBoolWordFull
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMRecordSensors
open PaperI.Native PCMKernelClosure PCMRecordInputSymbol PCMRecordScannedCell

def gateUnary (a:Nat) (f:Word→Bool) (w:Word):Word:=PCMGateWord.gateWord (asBit (f w)++List.replicate a true)

theorem gateUnary_rep (a:Nat) (f:Word→Bool) (hf:BRep f):WRep (gateUnary a f) :=
  PCMWordCompFull.wordComp PCMGateWord.gateWord _ PCMGateWord.gateWord_rep
    (ProducerClockFields.append_rep _ _ (PCMBoolWordFull.boolWord _ hf) (ProducerBasic.const_rep _))

theorem gateUnary_exact (a:Nat) (f:Word→Bool) (w:Word):
    gateUnary a f w=if f w then List.replicate a true else [] := by
  cases h:f w <;> simp [gateUnary,asBit,PCMGateWord.gateWord,h]

def inputUnary (w:Word):Word:=
  gateUnary 1 (inputSymbolCheck 1) w++gateUnary 2 (inputSymbolCheck 2) w++gateUnary 3 (inputSymbolCheck 3) w

theorem inputUnary_rep : WRep inputUnary :=
  ProducerClockFields.append_rep _ _
    (ProducerClockFields.append_rep _ _ (gateUnary_rep _ _ (inputSymbolCheck_rep _))
      (gateUnary_rep _ _ (inputSymbolCheck_rep _)))
    (gateUnary_rep _ _ (inputSymbolCheck_rep _))

theorem inputUnary_exact (F:Word) (h:Nat) (hh:h<F.length+2):
    inputUnary (pairRaw F (oneHot (F.length+2) h))=List.replicate (inputSymbol F h) true := by
  have hd:decodeHot (F.length+2) (oneHot (F.length+2) h)=some h:=decodeHot_exact.mpr ⟨hh,rfl⟩
  have he (a:Nat):inputSymbolCheck a (pairRaw F (oneHot (F.length+2) h))=decide (inputSymbol F h=a):=by
    apply Bool.eq_iff_iff.mpr
    rw [inputSymbolCheck_exact,hd]
    simp
  have hx:=inputSymbol_bound F h
  have H: inputSymbol F h=0∨inputSymbol F h=1∨inputSymbol F h=2∨inputSymbol F h=3:=by omega
  rcases H with H|H|H|H <;>
    simp [inputUnary,gateUnary_exact,he,H]

def workUnary (w:Word):Word:=
  gateUnary 1 (cellSymbolCheck 1) w++gateUnary 2 (cellSymbolCheck 2) w

theorem workUnary_rep : WRep workUnary :=
  ProducerClockFields.append_rep _ _ (gateUnary_rep _ _ (cellSymbolCheck_rep _))
    (gateUnary_rep _ _ (cellSymbolCheck_rep _))

theorem workUnary_exact (xs:List Nat) (i:Nat) (hi:i<xs.length) (hx:xs.getD i 0<3):
    workUnary (pairRaw (oneHot xs.length i) (PCMRecordTapeCells.flatTrit xs))=List.replicate (xs.getD i 0) true := by
  have he (a:Nat) (ha:a<3):cellSymbolCheck a (pairRaw (oneHot xs.length i) (PCMRecordTapeCells.flatTrit xs))=
      decide (xs.getD i 0=a):=by
    apply Bool.eq_iff_iff.mpr
    rw [cellSymbolCheck_exact _ _ _ hi ha hx]
    simp
  have H:xs.getD i 0=0∨xs.getD i 0=1∨xs.getD i 0=2:=by omega
  rcases H with H|H|H <;>
    simp only [workUnary,gateUnary_exact,he 1 (by decide),he 2 (by decide),H] <;> decide

end ATG.PaperII.PCMRecordSensors

#print axioms ATG.PaperII.PCMRecordSensors.gateUnary_rep
#print axioms ATG.PaperII.PCMRecordSensors.gateUnary_exact
#print axioms ATG.PaperII.PCMRecordSensors.inputUnary_rep
#print axioms ATG.PaperII.PCMRecordSensors.inputUnary_exact
#print axioms ATG.PaperII.PCMRecordSensors.workUnary_rep
#print axioms ATG.PaperII.PCMRecordSensors.workUnary_exact
