import StaticKeep3253
import LivePatch3245
namespace ATG.PAResearch.L3253
open ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem liveGood3253(q b n T i e W F s:A.α)
    (hStatic:Static3229 A P q b e W)(hShape:shapeI2997 M q b n T i W)
    (hi:ltP A i T)(hLive:ltP A s q)(hState:(M).bit (stateAtI M q b n T i s) W):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))∧
      (∀k off,leP A k T→ k ≠A.succ i→ ltP A off (width2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) k off) V↔
          (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) k off) W))∧
      shapeI2997 M q b n T (A.succ i) V∧
      Static3229 A P q b e V∧
      Eval M (stepEnvI M q b n T i A.zero) (stringsI M e V F) (dynStep .decision (free 4) 0):=by
  obtain ⟨hh,a,w0,w1,w2,w3,w4,nextS,act,nextH,hhb,hhead,ha,his,r0,r1,r2,r3,r4,hS,hact,hH,hm,hplan⟩:=
    liveRowPlan3237 A P q b n T i e W F s hStatic hShape hi hLive
  let r:=scanRowI M s a w0 w1 w2 w3 w4
  obtain ⟨oa,ob,na,nb,wa,wb,hp⟩:=plansFive3245 A P q b n T i r e W hplan
  have htarget:leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  have hsB:leP A nextS (sc M q):=by rw [scEq3005 A P];exact hS.1
  obtain ⟨V,H⟩:=packedFields3245 A P q b n T i (A.succ i) W nextS nextH oa ob na nb wa wb htarget hsB hH
  have hiT:leP A i T:=lt_le A _ _ hi
  have hne:i≠A.succ i:=by intro he;have hh:=lt_self_succ A C i;rw [←he] at hh;exact ATG.PAResearch.L2525.lt_irrefl A C _ hh
  have jb(k:Nat)(hk:k<5):ltP A (num M k) (num M 5):=by
    rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P k 4 (by omega))
  have read(j w:A.α)(hj:ltP A j (num M 5))(hr:readI M q b n T i j w W):leP A w (num M 2)∧readI M q b n T i j w V:=by
    obtain ⟨p,hp,hbit,hpair⟩:=hr
    have hc:=keepCell3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb i j p H hiT hne hj hp
    exact ⟨tritBound3245 A P W _ w hpair,p,hp,(keepHead3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb i j p H hiT hne hj hp).mpr hbit,
      (pairTransport3245 A P W V _ _ w hc.1.symm hc.2.symm).mp hpair⟩
  obtain ⟨b0,r0'⟩:=read _ _ (jb 0 (by decide)) r0
  obtain ⟨b1,r1'⟩:=read _ _ (jb 1 (by decide)) r1
  obtain ⟨b2,r2'⟩:=read _ _ (jb 2 (by decide)) r2
  obtain ⟨b3,r3'⟩:=read _ _ (jb 3 (by decide)) r3
  obtain ⟨b4,r4'⟩:=read _ _ (jb 4 (by decide)) r4
  have hbS:leP A s (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hLive) (add_ge_left A _ _)
  have hTarget:shapeI2997 M q b n T (A.succ i) V:=by
    refine ⟨⟨nextS,hsB,H.state⟩,⟨nextH,hH,H.input⟩,?_⟩
    intro j hj hj'
    have hJ:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
    obtain ⟨hoi,hoT,hoBit,hn,hnT,hwr,hwrBit,mv,hmv,hmvBit,hmove⟩:=hp j hJ
    refine ⟨⟨beta E na nb j,hn,hnT,fun p hpT=>H.head j p hJ hpT⟩,?_⟩
    intro p hpT
    classical
    by_cases he:p=beta E oa ob j
    · subst p
      exact ⟨beta E wa wb j,hwr,packedWrite3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb j H hJ hoT hwr⟩
    · obtain ⟨v,hv,hpair⟩:=(hShape.2.2 j hj hj').2 p hpT
      obtain ⟨h0,h1⟩:=packedUnchanged3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb j p H hJ hpT he
      exact ⟨v,hv,(pairTransport3245 A P W V _ _ v h0.symm h1.symm).mp hpair⟩
  have hStat:Static3229 A P q b e V:=staticKeep3253 A P q b e W V hStatic
    (by rw [H.len];exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))) H.rank
  refine ⟨V,H.len,H.rank,H.keep,hTarget,hStat,(dynStepExact M q b n T i e V F).mpr ?_⟩
  refine ⟨s,hbS,(keepState3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb i s H hiT hne hbS).mpr hState,?_ ,
      fun h=>False.elim (lt_not_le A C _ _ hLive h)⟩
  intro _
  refine ⟨hh,hhb,(keepInput3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb i hh H hiT hne hhb).mpr hhead,
    a,ha,his,w0,b0,w1,b1,w2,b2,w3,b3,w4,b4,⟨r0',r1',r2',r3',r4'⟩,?_,?_,?_⟩
  · refine ⟨nextS,hsB,?_,?_⟩
    · rw [scEq3005 A P];exact (H.state nextS hsB).mpr rfl
    · intro j _ hj
      have hj':ltP A j b:=(strictPA3085 A P _ _).mp hj
      have hidx:ltP A nextS (A.add q (num M 2)):=by
        change ltP A nextS (qSize2973 A P q)
        rw [qSizeSucc3245 A P];exact (lt_succ_le A C _ _).mpr hsB
      have hb:=rowAddrBound2965 A P A.zero b (A.add q (num M 2)) nextS j hidx hj'
      unfold rowAddr2965 at hb;rw [zero_add A C,zero_add A C] at hb
      exact (hS.2 j hj').trans ((H.rank _ hb).symm)
  · refine ⟨act,tritBound3245 A P e _ act hact,hact,nextH,hH,?_,hm⟩
    rw [scEq3005 A P];exact (H.input nextH hH).mpr rfl
  · intro j _ hj
    have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj
    obtain ⟨hoi,hoT,hoBit,hn,hnT,hwr,hwrBit,mv,hmv,hmvBit,hmove⟩:=hp j hj'
    let old:=beta E oa ob j;let new:=beta E na nb j;let wr:=beta E wa wb j
    refine ⟨old,hoT,(keepHead3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb i j old H hiT hne hj' hoT).mpr hoBit,
      new,hnT,?_,wr,hwr,hwrBit,mv,hmv,hmvBit,hmove,?_⟩
    · rw [scEq3005 A P];exact (H.head j new hj' hnT).mpr rfl
    · intro p hpT
      rw [scEq3005 A P]
      refine ⟨?_,?_⟩
      · intro he;subst p
        exact packedWrite3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb j H hj' hoT hwr
      · intro he
        obtain ⟨h0,h1⟩:=keepCell3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb i j p H hiT hne hj' hpT
        obtain ⟨k0,k1⟩:=packedUnchanged3245 A P q b n T i (A.succ i) W V nextS nextH oa ob na nb wa wb j p H hj' hpT he
        exact ⟨h0.trans k0.symm,h1.trans k1.symm⟩
#print axioms liveGood3253
end ATG.PAResearch.L3253
