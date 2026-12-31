import CropFormula3420
import WorkOffsets3404
import SearchKeep3404
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.L2781 ATG.PAResearch.Z3379 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem cropCtrl3420(off i U R oldWidth HB CBZ CBT ZS TS:A.α)
    (hCB:CBZ=A.add HB (A.mul (num M 2) ZS))(hoff:ltP A off HB):
    CropRel3420 A P off i U R oldWidth HB CBZ CBT ZS TS↔(M).bit (rowAddr2965 A R oldWidth i off) U:=by
  constructor
  · rintro (⟨_,h⟩|⟨j,p,_,_,he,_⟩|⟨j,p,r,_,_,_,he,_⟩)
    · exact h
    · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A _ _))
    · have hb:leP A HB CBZ:=hCB.symm ▸ add_ge_left A _ _
      exact False.elim (lt_not_le A C _ _ hoff (le_trans A C _ _ _ hb (he.symm ▸ add_ge_left A _ _)))
  · intro h;exact Or.inl ⟨hoff,h⟩
include P in
theorem cropHead3420(i U R oldWidth HB CBZ CBT ZS TS j p:A.α)
    (hCB:CBZ=A.add HB (A.mul (num M 2) ZS))(hj:ltP A j (num M 2))(hp:ltP A p ZS):
    CropRel3420 A P (A.add HB (A.add (A.mul j ZS) p)) i U R oldWidth HB CBZ CBT ZS TS↔
      (M).bit (rowAddr2965 A R oldWidth i (A.add HB (A.add (A.mul j TS) p))) U:=by
  constructor
  · rintro (⟨hlt,_⟩|⟨k,r,_,hr,he,h⟩|⟨k,r,t,_,_,_,he,_⟩)
    · exact False.elim (lt_not_le A C _ _ hlt (add_ge_left A _ _))
    · obtain ⟨rfl,rfl⟩:=offsetHeadInject3197 A P HB ZS j p k r hp hr he
      exact h
    · have hlt:=offsetHeadBound3404 A P HB ZS j p hj hp
      rw [←hCB,he] at hlt
      exact False.elim (lt_not_le A C _ _ hlt (add_ge_left A _ _))
  · intro h;exact Or.inr (Or.inl ⟨j,p,hj,hp,rfl,h⟩)
include P in
theorem cropCell3420(i U R oldWidth HB CBZ CBT ZS TS j p r:A.α)
    (hCB:CBZ=A.add HB (A.mul (num M 2) ZS))(hj:ltP A j (num M 2))(hp:ltP A p ZS)(hr:ltP A r (num M 2)):
    CropRel3420 A P (A.add CBZ (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)) i U R oldWidth HB CBZ CBT ZS TS↔
      (M).bit (rowAddr2965 A R oldWidth i (A.add CBT (A.add (A.mul (num M 2) (A.add (A.mul j TS) p)) r))) U:=by
  constructor
  · rintro (⟨hlt,_⟩|⟨k,t,hk,ht,he,_⟩|⟨k,t,u,_,ht,hu,he,h⟩)
    · have hb:leP A HB CBZ:=hCB.symm ▸ add_ge_left A _ _
      exact False.elim (lt_not_le A C _ _ hlt (le_trans A C _ _ _ hb (add_ge_left A _ _)))
    · have hh:=offsetHeadBound3404 A P HB ZS k t hk ht
      rw [←hCB,←he] at hh
      exact False.elim (lt_not_le A C _ _ hh (add_ge_left A _ _))
    · obtain ⟨rfl,rfl,rfl⟩:=offsetCellInject3197 A P CBZ ZS j p r k t u hp ht hr hu he
      exact h
  · intro h;exact Or.inr (Or.inr ⟨j,p,r,hj,hp,hr,rfl,h⟩)
#print axioms cropCtrl3420
#print axioms cropHead3420
#print axioms cropCell3420
end ATG.PAResearch.D3420
