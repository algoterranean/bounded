import PaperIIPCMRecordTapeCells
set_option maxHeartbeats 1500000
namespace ATG.PaperII.PCMRecordScannedCell
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHot PCMRecordSlices PCMRecordTapeCells PCMRecordHeadStep PCMRecordLocal

def offset (w:Word):Word:=List.replicate ((left w).findIdx id) true++List.replicate ((left w).findIdx id) true

theorem offset_rep : WRep offset := by
  have h:=PCMWordCompFull.wordComp _ _ hotIndex_rep PCMLeft.left_rep
  exact ProducerClockFields.append_rep _ _ h h

def scannedCell : Word→Word:=takeBy (fun _=>[true,true]) (dropBy offset right)

theorem scannedCell_rep : WRep scannedCell :=
  takeBy_rep _ _ (ProducerBasic.const_rep _) (dropBy_rep _ _ offset_rep PCMRight.right_rep)

theorem flatTrit_cell (xs:List Nat) (i:Nat) (hi:i<xs.length):
    ((flatTrit xs).drop (2*i)).take 2=beBits 2 (xs.getD i 0) := by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons a xs ih=>
    cases i with
    | zero=>
      change (beBits 2 a++flatTrit xs).take 2=beBits 2 a
      rw [List.take_append]
      simp [beBits_length]
    | succ i=>
      have h:i<xs.length:=by simpa using hi
      change ((beBits 2 a++flatTrit xs).drop (2*(i+1))).take 2=beBits 2 (xs.getD i 0)
      rw [List.drop_append]
      rw [List.drop_eq_nil_of_le (by rw [beBits_length];omega),List.nil_append,beBits_length,show 2*(i+1)-2=2*i by omega]
      exact ih i h

theorem scannedCell_exact (xs:List Nat) (i:Nat) (hi:i<xs.length):
    scannedCell (pairRaw (oneHot xs.length i) (flatTrit xs))=beBits 2 (xs.getD i 0) := by
  let w:=pairRaw (oneHot xs.length i) (flatTrit xs)
  have ho:(offset w).length=2*i:=by simp [w,offset,left_pair,oneHot_findIdx hi];omega
  have hr:right w=flatTrit xs:=right_pair _ _
  have hd:dropBy offset right w=(flatTrit xs).drop (2*i):=by
    rw [dropBy_exact _ _ _ (by rw [ho,hr,flatTrit_length];omega),ho,hr]
  change takeBy (fun _=>[true,true]) (dropBy offset right) w=_
  rw [takeBy_exact _ _ _ (by rw [hd,List.length_drop,flatTrit_length];simp;omega),hd]
  exact flatTrit_cell xs i hi

def cellSymbolCheck (a:Nat) (w:Word):Bool:=eqConst (beBits 2 a) (scannedCell w)

theorem cellSymbolCheck_rep (a:Nat):BRep (cellSymbolCheck a) :=
  PCMBooleanComp.boolComp (eqConst (beBits 2 a)) scannedCell (eqConst_rep _) scannedCell_rep

theorem cellSymbolCheck_exact (xs:List Nat) (i a:Nat) (hi:i<xs.length) (ha:a<3)
    (hx:xs.getD i 0<3):
    cellSymbolCheck a (pairRaw (oneHot xs.length i) (flatTrit xs))=true ↔ xs.getD i 0=a := by
  rw [cellSymbolCheck,scannedCell_exact _ _ hi]
  change (beBits 2 (xs.getD i 0)==beBits 2 a)=true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro h
    have he:=congrArg beValue h
    rw [beBits_value 2 _ (by omega : xs.getD i 0<2^2),beBits_value 2 _ (by omega : a<2^2)] at he
    exact he
  · intro h;rw [h]

end ATG.PaperII.PCMRecordScannedCell

#print axioms ATG.PaperII.PCMRecordScannedCell.offset_rep
#print axioms ATG.PaperII.PCMRecordScannedCell.scannedCell_rep
#print axioms ATG.PaperII.PCMRecordScannedCell.flatTrit_cell
#print axioms ATG.PaperII.PCMRecordScannedCell.scannedCell_exact
#print axioms ATG.PaperII.PCMRecordScannedCell.cellSymbolCheck_rep
#print axioms ATG.PaperII.PCMRecordScannedCell.cellSymbolCheck_exact
