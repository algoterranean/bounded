import WorkRule3404
import CropUnique3197
namespace ATG.PAResearch.D3404
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.TwoSorted
open Arithmetic (feval beta)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
def headOff3404(HB ZS j p:A.α):A.α:=A.add HB (A.add (A.mul j ZS) p)
noncomputable def cellOff3404(CB ZS j p r:A.α):A.α:=A.add CB (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)
def WorkRel3404(off HB CB ZS base width srcI W oa ob na nb wa wb:A.α):Prop:=
  HeadRuleI3404 A P off HB ZS na nb∨CellRuleI3404 A P off CB ZS base width srcI W oa ob wa wb
include P in
theorem workRuleExact3404(off i HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (workParams3404 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act))) workRule3404↔
    WorkRel3404 A P off HB CB ZS base width srcI W oa ob na nb wa wb:=by
  unfold workRule3404 WorkRel3404
  rw [Arithmetic.dor_eval,headRuleExact3404 A P,cellRuleExact3404 A P]
include P in
theorem offsetHeadBound3404(HB ZS j p:A.α)(hj:ltP A j (num M 2))(hp:ltP A p ZS):
    ltP A (A.add HB (A.add (A.mul j ZS) p)) (A.add HB (A.mul (num M 2) ZS)):=by
  have h:=rowAddrBound2965 A P HB ZS (num M 2) j p hj hp
  unfold rowAddr2965 at h;rw [add_assoc A C] at h;exact h
include P in
theorem workHeadOffset3404(HB CB ZS base width srcI W oa ob na nb wa wb j p:A.α)
    (hc:CB=A.add HB (A.mul (num M 2) ZS))(hj:ltP A j (num M 2))(hp:ltP A p ZS):
    WorkRel3404 A P (headOff3404 A HB ZS j p) HB CB ZS base width srcI W oa ob na nb wa wb↔p=beta E na nb j:=by
  unfold WorkRel3404 HeadRuleI3404 CellRuleI3404 headOff3404
  constructor
  · rintro (⟨k,t,_,ht,he,hb⟩|⟨k,t,r,_,_,_,he,_⟩)
    · obtain ⟨rfl,rfl⟩:=offsetHeadInject3197 A P HB ZS j p k t hp ht he
      exact hb
    · have hu:=offsetHeadBound3404 A P HB ZS j p hj hp
      rw [←hc,he] at hu
      exact False.elim (lt_not_le A C _ _ hu (add_ge_left A _ _))
  · exact fun he=>Or.inl ⟨j,p,hj,hp,rfl,he⟩
include P in
theorem workCellOffset3404(HB CB ZS base width srcI W oa ob na nb wa wb j p r:A.α)
    (hc:CB=A.add HB (A.mul (num M 2) ZS))(hj:ltP A j (num M 2))(hp:ltP A p ZS)(hr:ltP A r (num M 2)):
    WorkRel3404 A P (cellOff3404 A P CB ZS j p r) HB CB ZS base width srcI W oa ob na nb wa wb↔
      ((p=beta E oa ob j∧WriteBitI3404 A P r (beta E wa wb j))∨
       (p≠beta E oa ob j∧(M).bit (rowAddr2965 A base width srcI (cellOff3404 A P CB ZS j p r)) W)):=by
  unfold WorkRel3404 HeadRuleI3404 CellRuleI3404 cellOff3404
  constructor
  · rintro (⟨k,t,hk,ht,he,_⟩|⟨k,t,u,_,ht,hu,he,h⟩)
    · have hu:=offsetHeadBound3404 A P HB ZS k t hk ht
      rw [←hc,←he] at hu
      exact False.elim (lt_not_le A C _ _ hu (add_ge_left A _ _))
    · obtain ⟨rfl,rfl,rfl⟩:=offsetCellInject3197 A P CB ZS j p r k t u hp ht hr hu he
      exact h
  · intro h
    exact Or.inr ⟨j,p,r,hj,hp,hr,rfl,h⟩
#print axioms workRuleExact3404
#print axioms workHeadOffset3404
#print axioms workCellOffset3404
end ATG.PAResearch.D3404
