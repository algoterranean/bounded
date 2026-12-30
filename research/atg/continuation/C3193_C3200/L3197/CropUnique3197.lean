import CropFormula3197
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem offsetHeadBound3197(HB ZS j p:A.α)(hj:ltP A j (num M 5))(hp:ltP A p ZS):
    ltP A (A.add HB (A.add (A.mul j ZS) p)) (A.add HB (A.mul (num M 5) ZS)):=by
  have h:=rowAddrBound2965 A P HB ZS (num M 5) j p hj hp
  unfold rowAddr2965 at h;rw [add_assoc A C] at h;exact h
include P in
theorem offsetHeadInject3197(HB ZS j p k r:A.α)(hp:ltP A p ZS)(hr:ltP A r ZS)
    (he:A.add HB (A.add (A.mul j ZS) p)=A.add HB (A.add (A.mul k ZS) r)):j=k∧p=r:=by
  exact rowAddrInject2965 A P HB ZS j p k r hp hr (by unfold rowAddr2965;rw [add_assoc A C,add_assoc A C];exact he)
include P in
theorem offsetCellInject3197(CB ZS j p r j' p' r':A.α)
    (hp:ltP A p ZS)(hp':ltP A p' ZS)(hr:ltP A r (num M 2))(hr':ltP A r' (num M 2))
    (he:A.add CB (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)=
      A.add CB (A.add (A.mul (num M 2) (A.add (A.mul j' ZS) p')) r')):
    j=j'∧p=p'∧r=r':=by
  let k:=A.add (A.mul j ZS) p
  let k':=A.add (A.mul j' ZS) p'
  have he':A.add (A.mul (num M 2) k) r=A.add (A.mul (num M 2) k') r':=add_cancel_left A C _ _ _ he
  have eq:rowAddr2965 A A.zero (num M 2) k r=rowAddr2965 A A.zero (num M 2) k' r':=by
    unfold rowAddr2965;rw [zero_add A C,zero_add A C,mul_comm A C k (num M 2),mul_comm A C k' (num M 2)];exact he'
  obtain ⟨hk,hr'⟩:=rowAddrInject2965 A P A.zero (num M 2) k r k' r' hr hr' eq
  obtain ⟨hj,hp⟩:=offsetHeadInject3197 A P A.zero ZS j p j' p' hp hp' (congrArg (A.add A.zero) hk)
  exact ⟨hj,hp,hr'⟩

include P in
theorem cropCtrl3197(off i U R oldWidth HB CBZ CBT ZS TS:A.α)
    (hCB:CBZ=A.add HB (A.mul (num M 5) ZS))(hoff:ltP A off HB):
    CropRel3197 A P off i U R oldWidth HB CBZ CBT ZS TS↔(M).bit (rowAddr2965 A R oldWidth i off) U:=by
  constructor
  · rintro (⟨_,h⟩|⟨j,p,_,_,he,_⟩|⟨j,p,r,_,_,_,he,_⟩)
    · exact h
    · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A _ _))
    · have hb:leP A HB CBZ:=hCB.symm ▸ add_ge_left A _ _
      exact False.elim (lt_not_le A C _ _ hoff (le_trans A C _ _ _ hb (he.symm ▸ add_ge_left A _ _)))
  · intro h;exact Or.inl ⟨hoff,h⟩
include P in
theorem cropHead3197(i U R oldWidth HB CBZ CBT ZS TS j p:A.α)
    (hCB:CBZ=A.add HB (A.mul (num M 5) ZS))(hj:ltP A j (num M 5))(hp:ltP A p ZS):
    CropRel3197 A P (A.add HB (A.add (A.mul j ZS) p)) i U R oldWidth HB CBZ CBT ZS TS↔
      (M).bit (rowAddr2965 A R oldWidth i (A.add HB (A.add (A.mul j TS) p))) U:=by
  constructor
  · rintro (⟨hlt,_⟩|⟨k,r,_,hr,he,h⟩|⟨k,r,t,_,_,_,he,_⟩)
    · exact False.elim (lt_not_le A C _ _ hlt (add_ge_left A _ _))
    · obtain ⟨rfl,rfl⟩:=offsetHeadInject3197 A P HB ZS j p k r hp hr he
      exact h
    · have hlt:=offsetHeadBound3197 A P HB ZS j p hj hp
      rw [←hCB,he] at hlt
      exact False.elim (lt_not_le A C _ _ hlt (add_ge_left A _ _))
  · intro h;exact Or.inr (Or.inl ⟨j,p,hj,hp,rfl,h⟩)
include P in
theorem cropCell3197(i U R oldWidth HB CBZ CBT ZS TS j p r:A.α)
    (hCB:CBZ=A.add HB (A.mul (num M 5) ZS))(hj:ltP A j (num M 5))(hp:ltP A p ZS)(hr:ltP A r (num M 2)):
    CropRel3197 A P (A.add CBZ (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)) i U R oldWidth HB CBZ CBT ZS TS↔
      (M).bit (rowAddr2965 A R oldWidth i (A.add CBT (A.add (A.mul (num M 2) (A.add (A.mul j TS) p)) r))) U:=by
  constructor
  · rintro (⟨hlt,_⟩|⟨k,t,hk,ht,he,_⟩|⟨k,t,u,_,ht,hu,he,h⟩)
    · have hb:leP A HB CBZ:=hCB.symm ▸ add_ge_left A _ _
      exact False.elim (lt_not_le A C _ _ hlt (le_trans A C _ _ _ hb (add_ge_left A _ _)))
    · have hh:=offsetHeadBound3197 A P HB ZS k t hk ht
      rw [←hCB,←he] at hh
      exact False.elim (lt_not_le A C _ _ hh (add_ge_left A _ _))
    · obtain ⟨rfl,rfl,rfl⟩:=offsetCellInject3197 A P CBZ ZS j p r k t u hp ht hr hu he
      exact h
  · intro h;exact Or.inr (Or.inr ⟨j,p,r,hj,hp,hr,rfl,h⟩)
#print axioms offsetHeadBound3197
#print axioms offsetHeadInject3197
#print axioms offsetCellInject3197
#print axioms cropCtrl3197
#print axioms cropHead3197
#print axioms cropCell3197
end ATG.PAResearch.L2781
