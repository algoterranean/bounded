import RecordExact3189
import RowGrid2965
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.L2781
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "q" => num M 66
local notation "b" => num M 7

-- Environment [off,i,U,R,oldWidth,headBase,newCellBase,oldCellBase,newStride,oldStride].
def cropParams3420(U R oldWidth HB CBZ CBT ZS TS OBZ OBT:A.α):A.Env:=
  Arithmetic.push U (Arithmetic.push R (Arithmetic.push oldWidth (Arithmetic.push HB
    (Arithmetic.push CBZ (Arithmetic.push CBT (Arithmetic.push ZS (Arithmetic.push TS (Arithmetic.push OBZ (fun _=>OBT)))))))))
def cropEnv3420(off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT:A.α):A.Env:=
  Arithmetic.push off (Arithmetic.push i (cropParams3420 A U R oldWidth HB CBZ CBT ZS TS OBZ OBT))
def oldAddrTerm3420(R width i off:PATerm):PATerm:=.add (.add R (.mul i width)) off
def oldCtrlD3420:DFormula:=
  dand (dlt (.var 0) (.var 5)) (bitD (.var 2) (oldAddrTerm3420 (.var 3) (.var 4) (.var 1) (.var 0)))
-- [p,j,off,i,U,R,oldWidth,HB,CBZ,CBT,ZS,TS]
def oldHeadD3420:DFormula:=.ex (.ex (dand (dlt (.var 1) (nTerm3101 2))
  (dand (dlt (.var 0) (.var 10))
    (dand (.eq (.var 2) (.add (.var 7) (.add (.mul (.var 1) (.var 10)) (.var 0))))
      (bitD (.var 4) (oldAddrTerm3420 (.var 5) (.var 6) (.var 3)
        (.add (.var 7) (.add (.mul (.var 1) (.var 11)) (.var 0)))))))))
-- [r,p,j,off,i,U,R,oldWidth,HB,CBZ,CBT,ZS,TS]
def oldCellD3420:DFormula:=.ex (.ex (.ex (dand (dlt (.var 2) (nTerm3101 2))
  (dand (dlt (.var 1) (.var 11))
    (dand (dlt (.var 0) (nTerm3101 2))
      (dand (.eq (.var 3) (.add (.var 9) (.add (.mul (nTerm3101 2) (.add (.mul (.var 2) (.var 11)) (.var 1))) (.var 0))))
        (bitD (.var 5) (oldAddrTerm3420 (.var 6) (.var 7) (.var 4)
          (.add (.var 10) (.add (.mul (nTerm3101 2) (.add (.mul (.var 2) (.var 12)) (.var 1))) (.var 0)))))))))))
def cropD3420:DFormula:=dor oldCtrlD3420 (dor oldHeadD3420 oldCellD3420)
def cropHeader3420:DFormula:=bitD (.var 1) (.var 0)

def CropRel3420(off i U R oldWidth HB CBZ CBT ZS TS:A.α):Prop:=
  (ltP A off HB∧(M).bit (rowAddr2965 A R oldWidth i off) U)∨
  (∃j p,ltP A j (num M 2)∧ltP A p ZS∧off=A.add HB (A.add (A.mul j ZS) p)∧
    (M).bit (rowAddr2965 A R oldWidth i (A.add HB (A.add (A.mul j TS) p))) U)∨
  (∃j p r,ltP A j (num M 2)∧ltP A p ZS∧ltP A r (num M 2)∧
    off=A.add CBZ (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)∧
    (M).bit (rowAddr2965 A R oldWidth i (A.add CBT (A.add (A.mul (num M 2) (A.add (A.mul j TS) p)) r))) U)

include P in
theorem cropExact3420(off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT:A.α):
    feval E (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT) cropD3420↔
      CropRel3420 A P off i U R oldWidth HB CBZ CBT ZS TS:=by
  unfold cropD3420 CropRel3420
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval]
  apply or_congr
  · unfold oldCtrlD3420
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
    rfl
  apply or_congr
  · unfold oldHeadD3420
    change (∃j p,feval E (Arithmetic.push p (Arithmetic.push j (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT))) (dand _ _))↔_
    apply exists_congr;intro j;apply exists_congr;intro p
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H,nTermEval3101 A P,bitD_internal E H Q]
    rfl
  · unfold oldCellD3420
    change (∃j p r,feval E (Arithmetic.push r (Arithmetic.push p (Arithmetic.push j (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT)))) (dand _ _))↔_
    apply exists_congr;intro j;apply exists_congr;intro p;apply exists_congr;intro r
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H,
       nTermEval3101 A P,bitD_internal E H Q]
    simp only [oldAddrTerm3420,Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P]
    rfl

#print axioms cropExact3420
-- Length hot bits and payload bits are separate copied lanes, with
-- distinct original and clipped strides and output bases.
def oldLenD3420:DFormula:=.ex
  (dand (dlt (.var 0) (.var 9))
    (dand (.eq (.var 1) (.add (.var 11) (.var 0)))
      (bitD (.var 3) (oldAddrTerm3420 (.var 4) (.var 5) (.var 2)
        (.add (.var 12) (.var 0))))))
def oldBitD3420:DFormula:=.ex
  (dand (dlt (.var 0) (.var 9))
    (dand (.eq (.var 1) (.add (.var 11) (.add (.var 9) (.var 0))))
      (bitD (.var 3) (oldAddrTerm3420 (.var 4) (.var 5) (.var 2)
        (.add (.var 12) (.add (.var 10) (.var 0)))))))
def OutCropRel3420(off i U R oldWidth ZS TS OBZ OBT:A.α):Prop:=
  (∃p,ltP A p ZS∧off=A.add OBZ p∧(M).bit (rowAddr2965 A R oldWidth i (A.add OBT p)) U)∨
  (∃p,ltP A p ZS∧off=A.add OBZ (A.add ZS p)∧
    (M).bit (rowAddr2965 A R oldWidth i (A.add OBT (A.add TS p))) U)
def searchCropD3420:DFormula:=dor cropD3420 (dor oldLenD3420 oldBitD3420)
include P in
theorem outCropExact3420(off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT:A.α):
    feval E (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT) (dor oldLenD3420 oldBitD3420)↔
      OutCropRel3420 A P off i U R oldWidth ZS TS OBZ OBT:=by
  unfold OutCropRel3420
  rw [Arithmetic.dor_eval]
  apply or_congr
  · unfold oldLenD3420
    change (∃p,feval E (Arithmetic.push p (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT)) (dand _ _))↔_
    apply exists_congr;intro p
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
    rfl
  · unfold oldBitD3420
    change (∃p,feval E (Arithmetic.push p (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT)) (dand _ _))↔_
    apply exists_congr;intro p
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
    rfl
include P in
theorem searchCropExact3420(off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT:A.α):
    feval E (cropEnv3420 A off i U R oldWidth HB CBZ CBT ZS TS OBZ OBT) searchCropD3420↔
      CropRel3420 A P off i U R oldWidth HB CBZ CBT ZS TS∨OutCropRel3420 A P off i U R oldWidth ZS TS OBZ OBT:=by
  unfold searchCropD3420
  rw [Arithmetic.dor_eval,cropExact3420 A P,outCropExact3420 A P]
#print axioms outCropExact3420
#print axioms searchCropExact3420
end ATG.PAResearch.D3420
