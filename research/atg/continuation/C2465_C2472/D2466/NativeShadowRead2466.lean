import PaperIIPCMRecordScannedCell
import PaperIICanonicalOneHotNative
import PaperIIPCMPermitTableFull
namespace ATG.PaperII.NativeShadowRead2466
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMWordCompFull PCMRecordHeadStep PCMRecordSlices PCMRecordHot PCMRecordTapeCells PCMRecordLocal
open CanonicalClockNative (U)
open ConePack
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

def readPos (w:Word):Word:=U ((nth 4 w).findIdx id)
theorem readPos_rep:WRep readPos:=
  wordComp (fun w=>U (w.findIdx id)) (nth 4) hotIndex_rep (nth_rep 4)
def statePos (w:Word):Word:=U ((nth 0 w).findIdx id)
theorem statePos_rep:WRep statePos:=
  wordComp (fun w=>U (w.findIdx id)) (nth 0) hotIndex_rep (nth_rep 0)
def readOffset (w:Word):Word:=left w++left w
theorem readOffset_rep:WRep readOffset:=ProducerClockFields.append_rep _ _ PCMLeft.left_rep PCMLeft.left_rep
def readCells (w:Word):Word:=nth 9 (right w)
theorem readCells_rep:WRep readCells:=wordComp (nth 9) right (nth_rep 9) PCMRight.right_rep
def readBit (w:Word):Bool:=eqConst [true,false] (takeBy (fun _=>[true,true]) (dropBy readOffset readCells) w)
theorem readBit_rep:BRep readBit:=
  PCMBooleanComp.boolComp (eqConst [true,false]) (takeBy (fun _=>[true,true]) (dropBy readOffset readCells)) (eqConst_rep _) (takeBy_rep _ _ (ProducerBasic.const_rep _)
  (dropBy_rep _ _ readOffset_rep readCells_rep))
theorem readBit_exact (r:Word)(xs:List Nat)(i:Nat)(hi:i<xs.length)
    (hc:nth 9 r=flatTrit xs)(hx:xs.getD i 0<3):
    readBit (pairRaw (U i) r)=decide (xs.getD i 0=2):=by
  let w:=pairRaw (U i) r
  have hO:(readOffset w).length=2*i:=by simp [readOffset,w,left_pair,U];omega
  have hR:readCells w=flatTrit xs:=by simp [readCells,w,right_pair,hc]
  have hD:dropBy readOffset readCells w=(flatTrit xs).drop (2*i):=by
    rw [dropBy_exact _ _ _ (by rw [hR,hO,flatTrit_length];omega),hR,hO]
  change eqConst [true,false] (takeBy (fun _=>[true,true]) (dropBy readOffset readCells) w)=_
  rw [takeBy_exact _ _ _ (by rw [hD,List.length_drop,flatTrit_length];simp;omega),hD]
  change eqConst [true,false] (((flatTrit xs).drop (2*i)).take 2)=_
  rw [PCMRecordScannedCell.flatTrit_cell _ _ hi]
  have hh:xs.getD i 0=0∨xs.getD i 0=1∨xs.getD i 0=2:=by omega
  rcases hh with h|h|h <;> rw [h] <;> decide

def readTable (w:Word):Word:=PCMPermitTableAlgebra.boolTable readBit readPos id w
theorem readTable_rep:WRep readTable:=PCMPermitTableAlgebra.boolTable_rep PCMPermitTableFull.table _ _ _ readBit_rep readPos_rep PCMIdentity.identity_rep

def readFlat (w:Word):Word:=PCMFlattenFull.flatten (readTable w)
theorem readFlat_rep:WRep readFlat:=wordComp PCMFlattenFull.flatten readTable PCMFlattenFull.flatten_rep readTable_rep

def readOutput (w:Word):Word:=takeBy readPos readFlat w
theorem readOutput_rep:WRep readOutput:=takeBy_rep readPos readFlat readPos_rep readFlat_rep

theorem readOutput_exact (w:Word)(xs:List Nat)(h:Nat)
    (hpos:readPos w=U h)(hcell:nth 9 w=flatTrit xs)(hh:h<xs.length)
    (hx:∀ i<xs.length,xs.getD i 0<3):
    readOutput w=(xs.take h).map (fun s=>decide (s=2)):=by
  have ht:readTable w=encode ((List.range (h+1)).map fun i=>[decide (xs.getD i 0=2)]):=by
    unfold readTable
    rw [PCMPermitTableAlgebra.boolTable_exact,hpos]
    simp only [U,List.length_replicate,id_eq]
    apply congrArg encode
    apply List.map_congr_left
    intro i hi
    have hi':i<h+1:=List.mem_range.mp hi
    change [readBit (pairRaw (U i) w)] = [_]
    rw [readBit_exact _ _ _ (by omega) hcell (hx i (by omega))]
  have hf:readFlat w=(List.range (h+1)).map (fun i=>decide (xs.getD i 0=2)):=by
    rw [readFlat,ht,PCMFlattenFull.flatten_encoded]
    induction (List.range (h+1)) with
    | nil=>rfl
    | cons i L ih=>change _::_ = _::_; rw [ih]; rfl
  have hbound:(readPos w).length≤(readFlat w).length:=by rw [hpos,hf];simp [U]
  change takeBy readPos readFlat w=_
  rw [takeBy_exact readPos readFlat w hbound,hpos,hf]
  simp only [U,List.length_replicate]
  apply List.ext_getElem
  · simp [List.length_take,Nat.min_eq_left (by omega : h≤xs.length)]
  · intro i hi hj
    have hi' : i<xs.length:=by
      simp [List.length_take] at hj
      omega
    simp only [List.getElem_take,List.getElem_map,List.getElem_range]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
    rfl

#print axioms readBit_exact
#print axioms readOutput_rep
#print axioms readOutput_exact
end
end ATG.PaperII.NativeShadowRead2466
