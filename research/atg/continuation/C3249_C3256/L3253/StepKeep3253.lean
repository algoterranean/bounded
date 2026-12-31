import GridKeep3253
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3245
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem gridStep3253(q b n T target W V e F i:A.α)
    (H:GridKeep3253 A P q b n T target W V)(hi:ltP A i T)(hne:i≠target)(hne':A.succ i≠target)
    (h:Eval M (stepEnvI M q b n T i A.zero) (stringsI M e W F) (dynStep .decision (free 4) 0)):
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M e V F) (dynStep .decision (free 4) 0):=by
  have hb:leP A i T:=lt_le A _ _ hi
  have hb':leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  have nextEq:sc M i=A.succ i:=scEq3005 A P i
  obtain ⟨s,hs,hbit,hLive,hFreeze⟩:=(dynStepExact M q b n T i e W F).mp h
  refine (dynStepExact M q b n T i e V F).mpr ⟨s,hs,
    (gridState3253 A P q b n T target W V i s H hb hne hs).mpr hbit,?_,?_⟩
  · intro hlt
    obtain ⟨hh,hH,hhead,a,ha,his,w0,b0,w1,b1,w2,b2,w3,b3,w4,b4,hread,hns,hni,hw⟩:=hLive hlt
    let r:=scanRowI M s a w0 w1 w2 w3 w4
    refine ⟨hh,hH,(gridInput3253 A P q b n T target W V i hh H hb hne hH).mpr hhead,
      a,ha,his,w0,b0,w1,b1,w2,b2,w3,b3,w4,b4,?_,?_,?_,?_⟩
    · have rd(j w:A.α)(hj:ltP A j (num M 5))(h:readI M q b n T i j w W):readI M q b n T i j w V:=by
        obtain ⟨p,hp,hhead,hpair⟩:=h
        obtain ⟨h0,h1⟩:=gridCell3253 A P q b n T target W V i j p H hb hne hj hp
        exact ⟨p,hp,(gridHead3253 A P q b n T target W V i j p H hb hne hj hp).mpr hhead,
          (pairTransport3245 A P W V _ _ w h0.symm h1.symm).mp hpair⟩
      have jb(k:Nat)(hk:k<5):ltP A (num M k) (num M 5):=by
        rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P k 4 (by omega))
      exact ⟨rd _ _ (jb 0 (by decide)) hread.1,rd _ _ (jb 1 (by decide)) hread.2.1,
        rd _ _ (jb 2 (by decide)) hread.2.2.1,rd _ _ (jb 3 (by decide)) hread.2.2.2.1,
        rd _ _ (jb 4 (by decide)) hread.2.2.2.2⟩
    · obtain ⟨z,hz,hbitZ,hRank⟩:=hns
      refine ⟨z,hz,?_,?_⟩
      · rw [nextEq] at hbitZ ⊢
        exact (gridState3253 A P q b n T target W V (A.succ i) z H hb' hne' hz).mpr hbitZ
      · intro j hj hj'
        have hlt':ltP A j b:=(strictPA3085 A P _ _).mp hj'
        have hz':leP A z (A.succ q):=by rwa [←scEq3005 A P]
        exact (hRank j hj hj').trans ((H.rank _ (rankOffset3253 A P q b z j hz' hlt')).symm)
    · obtain ⟨a',ha',hap,p,hp,hbitP,hm⟩:=hni
      refine ⟨a',ha',hap,p,hp,?_,hm⟩
      rw [nextEq] at hbitP ⊢
      exact (gridInput3253 A P q b n T target W V (A.succ i) p H hb' hne' hp).mpr hbitP
    · intro j hj hj'
      have hJ:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
      obtain ⟨old,hold,hOld,new,hnew,hNew,wr,hwr,hwrp,mv,hmv,hmvp,hm,hu⟩:=hw j hj hj'
      refine ⟨old,hold,(gridHead3253 A P q b n T target W V i j old H hb hne hJ hold).mpr hOld,
        new,hnew,?_,wr,hwr,hwrp,mv,hmv,hmvp,hm,?_⟩
      · rw [nextEq] at hNew ⊢
        exact (gridHead3253 A P q b n T target W V (A.succ i) j new H hb' hne' hJ hnew).mpr hNew
      · intro p hp
        obtain ⟨hw',hc⟩:=hu p hp
        rw [nextEq] at hw' hc ⊢
        obtain ⟨h0,h1⟩:=gridCell3253 A P q b n T target W V i j p H hb hne hJ hp
        obtain ⟨k0,k1⟩:=gridCell3253 A P q b n T target W V (A.succ i) j p H hb' hne' hJ hp
        exact ⟨fun he=>(pairTransport3245 A P W V _ _ wr k0.symm k1.symm).mp (hw' he),
          fun he=>⟨h0.trans ((hc he).1.trans k0.symm),h1.trans ((hc he).2.trans k1.symm)⟩⟩
  · intro hterm j hj hj'
    have hoff:ltP A j (width2965 A P q n T):=(strictPA3085 A P _ _).mp hj'
    have hh:=hFreeze hterm j hj hj'
    rw [nextEq] at hh ⊢
    exact (H.row i j hb hne hoff).trans (hh.trans ((H.row (A.succ i) j hb' hne' hoff).symm))
#print axioms gridStep3253
end ATG.PAResearch.L3253
