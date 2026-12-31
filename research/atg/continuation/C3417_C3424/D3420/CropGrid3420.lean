import CropOut3420
import FirstSearch3420
import CropFields3419
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.Z3379 ATG.PAResearch.D3404 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3419
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

structure SearchCropGrid3420(q b n T Z U V:A.α):Prop where
  rank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a U)
  rows:∀i,leP A i Z→SearchCropSame3419 A P q b n T Z i U V

-- Actual new packed word. The static code and rank stay the same;
-- every field of each retained row is copied to its changed stride.
include P in
theorem searchCropGrid3420(q b n T Z e U F:A.α)
    (hs:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e U F) (staticFormula .search)):
    ∃V,(M).length V=sc M (searchArea3399 A P q b n Z)∧
      (M).bit (searchArea3399 A P q b n Z) V∧
      Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (staticFormula .search)∧
      SearchCropGrid3420 A P q b n T Z U V:=by
  let R:=rankSize2965 A P q b
  let wz:=sRowSize M q n Z
  let wt:=sRowSize M q n T
  let HB:=sHeadBase M q n
  let CBZ:=sCellBase M q n Z
  let CBT:=sCellBase M q n T
  let OBZ:=sOutBase M q n Z
  let OBT:=sOutBase M q n T
  let ZS:=sc M Z
  let TS:=sc M T
  let ρ:=cropParams3420 A U R wt HB CBZ CBT ZS TS OBZ OBT
  obtain ⟨V,hV,hr,hrow⟩:=markedRowGrid2965 A P searchCropD3420 cropHeader3420 R (A.succ Z) wz ρ
  have hrank(a:A.α)(ha:ltP A a R):((M).bit a V↔(M).bit a U):=by
    have hh:=hr a ha
    unfold cropHeader3420 at hh
    rw [bitD_internal E H Q] at hh
    exact hh
  have hlen:(M).length V=sc M (searchArea3399 A P q b n Z):=by
    unfold searchArea3399;rw [scEq3005 A P,scEq3005 A P];exact hV
  have hlenR:leP A R ((M).length V):=by
    rw [hV];exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hmark:(M).bit (searchArea3399 A P q b n Z) V:=actual_last_bit A P _ _ (by rw [←scEq3005 A P];exact hlen)
  have hstatic:=searchStaticKeep3404 A P q b n T e U V F hs hlenR hrank
  have hstatic':Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (staticFormula .search):=
    (formula_local _ (staticFormula_scoped .search)
      (n:=stepEnvI M q b n T A.zero A.zero) (n':=stepEnvI M q b n Z A.zero A.zero)
      (s:=stringsI M e V F) (s':=stringsI M e V F)
      (by intro j hj;interval_cases j<;>rfl) (by intro j hj;interval_cases j<;>rfl)).mp hstatic
  have raw(i off:A.α)(hi:leP A i Z)(ho:ltP A off wz):
      ((M).bit (rowAddr2965 A R wz i off) V↔
        CropRel3420 A P off i U R wt HB CBZ CBT ZS TS∨OutCropRel3420 A P off i U R wt ZS TS OBZ OBT):=
    (hrow i off ((lt_succ_le A C _ _).mpr hi) ho).trans
      (searchCropExact3420 A P off i U R wt HB CBZ CBT ZS TS OBZ OBT)
  have rawWork(i off:A.α)(hi:leP A i Z)(ho:ltP A off OBZ):
      ((M).bit (rowAddr2965 A R wz i off) V↔CropRel3420 A P off i U R wt HB CBZ CBT ZS TS):=by
    rw [raw i off hi (lt_le_trans A C _ _ _ ho (add_ge_left A _ _))]
    exact ⟨fun h=>h.elim id (fun h'=>False.elim (lt_not_le A C _ _ ho (cropOutLower3420 A P _ _ _ _ _ _ _ _ _ h'))),Or.inl⟩
  have rawOut(i off:A.α)(hi:leP A i Z)(ho:ltP A off wz)(hob:leP A OBZ off):
      ((M).bit (rowAddr2965 A R wz i off) V↔OutCropRel3420 A P off i U R wt ZS TS OBZ OBT):=by
    rw [raw i off hi ho]
    exact ⟨fun h=>h.elim (fun h'=>False.elim (lt_not_le A C _ _
      (cropWorkBelow3420 A P q n Z T off i U R wt h') hob)) id,Or.inr⟩
  have hHB:leP A HB OBZ:=le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  have ctrl(i off:A.α)(hi:leP A i Z)(ho:ltP A off HB):
      ((M).bit (rowAddr2965 A R wz i off) V↔(M).bit (rowAddr2965 A R wt i off) U):=
    (rawWork i off hi (lt_le_trans A C _ _ _ ho hHB)).trans
      (cropCtrl3420 A P off i U R wt HB CBZ CBT ZS TS rfl ho)
  have hstate(s:A.α)(hs':leP A s (sc M q)):ltP A s HB:=stateOffBelow3245 A P q n Z s hs'
  have hin(h:A.α)(hh:leP A h (sc M n)):ltP A (A.add (qSize2973 A P q) h) HB:=inputOffBelow3245 A P q n Z h hh
  have hlt(p:A.α)(hp:leP A p Z):ltP A p ZS:=by dsimp [ZS];rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp
  have cell(i j p r:A.α)(hi:leP A i Z)(hj:ltP A j (num M 2))(hp:leP A p Z)(hBit:ltP A r (num M 2)):
      ((M).bit (rowAddr2965 A R wz i (cellOff3404 A P CBZ ZS j p r)) V↔
       (M).bit (rowAddr2965 A R wt i (cellOff3404 A P CBT TS j p r)) U):=
    (rawWork i _ hi (searchCellBound3404 A P q n Z j p r hj hp hBit)).trans
      (cropCell3420 A P i U R wt HB CBZ CBT ZS TS j p r rfl hj (hlt p hp) hBit)
  refine ⟨V,hlen,hmark,hstatic',hrank,fun i hi=>?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s hs';exact ctrl i s hi (hstate s hs')
  · intro h hh;exact ctrl i _ hi (hin h hh)
  · intro j p hj hp
    exact (rawWork i _ hi (lt_le_trans A C _ _ _ (searchHeadBound3404 A P q n Z j p hj hp) (add_ge_left A _ _))).trans
      (cropHead3420 A P i U R wt HB CBZ CBT ZS TS j p rfl hj (hlt p hp))
  · intro j p hj hp
    constructor
    · rw [cellHighSearch3404 A P,cellHighSearch3404 A P]
      exact cell i j p A.zero hi hj hp (by rw [numTwo2965 A P];exact succ_pos A C _)
    · rw [cellLowSearch3404 A P,cellLowSearch3404 A P]
      exact cell i j p (oneA A) hi hj hp (by rw [numTwo2965 A P];exact lt_self_succ A C _)
  · intro p hp
    exact (rawOut i _ hi (searchOutLenBound3404 A P q n Z p hp) (add_ge_left A _ _)).trans
      (cropLen3420 A P i U R wt OBZ OBT ZS TS p (hlt p hp))
  · intro p hp
    exact (rawOut i _ hi (searchOutBitBound3404 A P q n Z p hp) (add_ge_left A _ _)).trans
      (cropBit3420 A P i U R wt OBZ OBT ZS TS p (hlt p hp))
#print axioms searchCropGrid3420
end ATG.PAResearch.D3420
