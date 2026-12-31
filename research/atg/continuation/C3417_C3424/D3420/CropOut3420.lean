import CropWork3420
import SearchKeep3404
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem cropWorkBelow3420(q n Z T off i U R oldWidth:A.α)
    (h:CropRel3420 A P off i U R oldWidth (sHeadBase M q n) (sCellBase M q n Z) (sCellBase M q n T)
      (sc M Z) (sc M T)):
    ltP A off (sOutBase M q n Z):=by
  rcases h with ⟨h,_⟩|⟨j,p,hj,hp,rfl,_⟩|⟨j,p,r,hj,hp,hr,rfl,_⟩
  · exact lt_le_trans A C _ _ _ h (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
  · exact lt_le_trans A C _ _ _ (offsetHeadBound3404 A P _ _ _ _ hj hp) (add_ge_left A _ _)
  · exact searchCellBound3404 A P q n Z j p r hj (by rw [scEq3005 A P] at hp;exact (lt_succ_le A C _ _).mp hp) hr
include P in
theorem cropOutLower3420(off i U R oldWidth ZS TS OBZ OBT:A.α)
    (h:OutCropRel3420 A P off i U R oldWidth ZS TS OBZ OBT):leP A OBZ off:=by
  rcases h with ⟨p,_,rfl,_⟩|⟨p,_,rfl,_⟩ <;> exact add_ge_left A _ _
include P in
theorem cropLen3420(i U R oldWidth OBZ OBT ZS TS p:A.α)(hp:ltP A p ZS):
    OutCropRel3420 A P (A.add OBZ p) i U R oldWidth ZS TS OBZ OBT↔
      (M).bit (rowAddr2965 A R oldWidth i (A.add OBT p)) U:=by
  constructor
  · rintro (⟨j,_,he,h⟩|⟨j,_,he,_⟩)
    · have h':p=j:=add_cancel_left A C _ _ _ he
      subst j;exact h
    · have h':p=A.add ZS j:=add_cancel_left A C _ _ _ he
      exact False.elim (lt_not_le A C _ _ hp (h'.symm ▸ add_ge_left A ZS j))
  · intro h;exact Or.inl ⟨p,hp,rfl,h⟩
include P in
theorem cropBit3420(i U R oldWidth OBZ OBT ZS TS p:A.α)(hp:ltP A p ZS):
    OutCropRel3420 A P (A.add OBZ (A.add ZS p)) i U R oldWidth ZS TS OBZ OBT↔
      (M).bit (rowAddr2965 A R oldWidth i (A.add OBT (A.add TS p))) U:=by
  constructor
  · rintro (⟨j,hj,he,_⟩|⟨j,_,he,h⟩)
    · have h':A.add ZS p=j:=add_cancel_left A C _ _ _ he
      exact False.elim (lt_not_le A C _ _ hj (h' ▸ add_ge_left A ZS p))
    · have h':p=j:=add_cancel_left A C _ _ _ (add_cancel_left A C _ _ _ he)
      subst j;exact h
  · intro h;exact Or.inr ⟨p,hp,rfl,h⟩
#print axioms cropWorkBelow3420
#print axioms cropOutLower3420
#print axioms cropLen3420
#print axioms cropBit3420
end ATG.PAResearch.D3420
