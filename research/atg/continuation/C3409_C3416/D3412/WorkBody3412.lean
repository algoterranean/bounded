import TwoPlans3412
import PackedCells3412
namespace ATG.PAResearch.D3412
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (beta)
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def PaidWorkPlan3412(q b n T i r code W oa ob na nb wa wb:A.α):Prop:=
    ∀j,ltP A j (num M 2)→
      let old:=beta E oa ob j;let new:=beta E na nb j;let wr:=beta E wa wb j
      leP A old i∧leP A old T∧(M).bit (sHeadAt M q b n T i j old) W∧
      leP A new (A.succ i)∧leP A new T∧
      leP A wr (num M 2)∧pairAtI M code (sAction M q b r j) wr∧
      ∃mv,leP A mv (num M 2)∧pairAtI M code (sAction M q b r (A.add (sc M (num M 2)) j)) mv∧
        moveI M old new mv

def WorkShape3412(q b n T i W:A.α):Prop:=
    ∀j,leP A j (num M 2)→ltI M j (num M 2)→
      (∃p,leP A p i∧leP A p T∧∀r,leP A r T→((M).bit (sHeadAt M q b n T i j r) W↔r=p))∧
      ∀p,leP A p T→∃v,leP A v (num M 2)∧pairAtI M W (sCellAt M q b n T i j p) v

include P in
theorem packedWorkShape3412(q b n T i r e W V s h oa ob na nb wa wb oldL newL act:A.α)
    (H:SearchPacked3404 A P q b n T i (A.succ i) W V s h oa ob na nb wa wb oldL newL act)
    (hp:PaidWorkPlan3412 A P q b n T i r e W oa ob na nb wa wb)
    (hShape:sShape M q b n T i W):
    WorkShape3412 A P q b n T (A.succ i) V:=by
  intro j hj hj'
  have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj'
  obtain ⟨hoi,hoT,hoBit,hn,hnT,hwr,hwrBit,mv,hmv,hmvBit,hmove⟩:=hp j hJ
  refine ⟨⟨beta E na nb j,hn,hnT,fun p hpT=>H.head j p hJ hpT⟩,?_⟩
  intro p hpT
  classical
  by_cases he:p=beta E oa ob j
  · subst p
    exact ⟨beta E wa wb j,hwr,packedWrite3412 A P q b n T i (A.succ i) W V s h oa ob na nb wa wb oldL newL act j H hJ hoT hwr⟩
  · obtain ⟨v,hv,hpair⟩:=(hShape.2.2.1 j hj hj').2 p hpT
    obtain ⟨h0,h1⟩:=packedUnchanged3412 A P q b n T i (A.succ i) W V s h oa ob na nb wa wb oldL newL act j p H hJ hpT he
    exact ⟨v,hv,(pairTransport3245 A P W V _ _ v h0.symm h1.symm).mp hpair⟩

include P in
theorem packedNextWork3412(q b n T i r e W V s h oa ob na nb wa wb oldL newL act:A.α)
    (H:SearchPacked3404 A P q b n T i (A.succ i) W V s h oa ob na nb wa wb oldL newL act)
    (hp:PaidWorkPlan3412 A P q b n T i r e W oa ob na nb wa wb)
    (oldSame:SearchSame3404 A P q b n T i i W V):
    sNextWork M q b n T i r e V:=by
  intro j _ hj
  have hj':ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj
  obtain ⟨hoi,hoT,hoBit,hn,hnT,hwr,hwrBit,mv,hmv,hmvBit,hmove⟩:=hp j hj'
  let old:=beta E oa ob j;let new:=beta E na nb j;let wr:=beta E wa wb j
  refine ⟨old,hoT,(oldSame.head j old hj' hoT).mpr hoBit,
    new,hnT,?_,wr,hwr,hwrBit,mv,hmv,hmvBit,hmove,?_⟩
  · rw [scEq3005 A P];exact (H.head j new hj' hnT).mpr rfl
  · intro p hpT
    rw [scEq3005 A P]
    refine ⟨?_,?_⟩
    · intro he;subst p
      exact packedWrite3412 A P q b n T i (A.succ i) W V s h oa ob na nb wa wb oldL newL act j H hj' hoT hwr
    · intro he
      obtain ⟨h0,h1⟩:=oldSame.cell j p hj' hpT
      obtain ⟨k0,k1⟩:=packedUnchanged3412 A P q b n T i (A.succ i) W V s h oa ob na nb wa wb oldL newL act j p H hj' hpT he
      exact ⟨h0.trans k0.symm,h1.trans k1.symm⟩

include P in
theorem searchReadKeep3412(q b n T i W V j w:A.α)
    (S:SearchSame3404 A P q b n T i i W V)(hj:ltP A j (num M 2))
    (hr:sRead M q b n T i j w W):sRead M q b n T i j w V:=by
  obtain ⟨p,hp,hbit,hpair⟩:=hr
  obtain ⟨h0,h1⟩:=S.cell j p hj hp
  exact ⟨p,hp,(S.head j p hj hp).mpr hbit,(pairTransport3245 A P W V _ _ w h0.symm h1.symm).mp hpair⟩
#print axioms packedWorkShape3412
#print axioms packedNextWork3412
#print axioms searchReadKeep3412
end ATG.PAResearch.D3412
