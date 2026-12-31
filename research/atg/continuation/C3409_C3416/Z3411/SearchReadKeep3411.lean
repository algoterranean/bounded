import SearchFreeze3404
namespace ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem searchKeepRow3411(q b n T target W V i:A.α)(K:SearchKeep3404 A P q b n T target W V)
    (hi:leP A i T)(hne:i≠target):SearchSame3404 A P q b n T i i W V:=
  searchSame3404 A P q b n T i i W V (fun off ho=>K.row i off hi hne ho)

include P in
theorem searchEarlierShape3411(q b n T target W V i:A.α)(K:SearchKeep3404 A P q b n T target W V)
    (hi:leP A i T)(hne:i≠target)(h:sShape M q b n T i W):sShape M q b n T i V:=
  searchShapeKeep3404 A P q b n T i i W V h (le_refl A C _) (searchKeepRow3411 A P q b n T target W V i K hi hne)

include P in
theorem searchReadKeep3411(q b n T i W V j a:A.α)(S:SearchSame3404 A P q b n T i i W V)
    (hj:ltP A j (num M 2))(h:sRead M q b n T i j a W):sRead M q b n T i j a V:=by
  obtain ⟨p,hp,hhead,hpair⟩:=h
  obtain ⟨h0,h1⟩:=S.cell j p hj hp
  exact ⟨p,hp,(S.head j p hj hp).mpr hhead,
    (pairTransport3245 A P V W _ _ a h0 h1).mpr hpair⟩

include P in
theorem searchNextStateKeep3411(q b n T i r e W V:A.α)
    (S:SearchSame3404 A P q b n T (sc M i) (sc M i) W V)
    (hRank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))
    (h:sNextState M q b n T i r e W):sNextState M q b n T i r e V:=by
  obtain ⟨z,hz,hbitZ,hR⟩:=h
  refine ⟨z,hz,(S.state z hz).mpr hbitZ,?_⟩
  intro j hj hj'
  have hjb:ltP A j b:=(strictPA3085 A P _ _).mp hj'
  have hzb:leP A z (A.succ q):=by rwa [←scEq3005 A P]
  exact (hR j hj hj').trans ((hRank _ (rankOffset3253 A P q b z j hzb hjb)).symm)

include P in
theorem searchNextInputKeep3411(q b n T i r h e W V:A.α)
    (S:SearchSame3404 A P q b n T (sc M i) (sc M i) W V)
    (H:sNextInput M q b n T i r h e W):sNextInput M q b n T i r h e V:=by
  obtain ⟨a,ha,hact,new,hn,hbit,hm⟩:=H
  exact ⟨a,ha,hact,new,hn,(S.input new hn).mpr hbit,hm⟩

include P in
theorem searchNextWorkKeep3411(q b n T i r e W V:A.α)
    (S:SearchSame3404 A P q b n T i i W V)
    (S':SearchSame3404 A P q b n T (sc M i) (sc M i) W V)
    (h:sNextWork M q b n T i r e W):sNextWork M q b n T i r e V:=by
  intro j hj hj'
  have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj'
  obtain ⟨old,hold,hOld,new,hnew,hNew,wr,hwr,hwrp,mv,hmv,hmvp,hm,hu⟩:=h j hj hj'
  refine ⟨old,hold,(S.head j old hJ hold).mpr hOld,new,hnew,(S'.head j new hJ hnew).mpr hNew,
    wr,hwr,hwrp,mv,hmv,hmvp,hm,?_⟩
  intro p hp
  obtain ⟨hw,hc⟩:=hu p hp
  obtain ⟨h0,h1⟩:=S.cell j p hJ hp
  obtain ⟨k0,k1⟩:=S'.cell j p hJ hp
  exact ⟨fun he=>(pairTransport3245 A P V W _ _ wr k0 k1).mpr (hw he),
    fun he=>⟨h0.trans ((hc he).1.trans k0.symm),h1.trans ((hc he).2.trans k1.symm)⟩⟩

include P in
theorem searchNextOutKeep3411(q b n T i r e W V:A.α)
    (S:SearchSame3404 A P q b n T i i W V)
    (S':SearchSame3404 A P q b n T (sc M i) (sc M i) W V)
    (h:sNextOut M q b n T i r e W):sNextOut M q b n T i r e V:=by
  obtain ⟨old,hold,hOld,new,hnew,hNew,act,hact,hAct,hr,hpre⟩:=h
  refine ⟨old,hold,(S.len old hold).mpr hOld,new,hnew,(S'.len new hnew).mpr hNew,act,hact,hAct,?_,?_⟩
  · rcases hr with hs|⟨hn,he,hbit⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hn,he,(S'.out old hold).trans hbit⟩
  · intro j hj hj'
    exact (S.out j hj).trans ((hpre j hj hj').trans (S'.out j hj).symm)

#print axioms searchKeepRow3411
#print axioms searchEarlierShape3411
#print axioms searchReadKeep3411
#print axioms searchNextStateKeep3411
#print axioms searchNextInputKeep3411
#print axioms searchNextWorkKeep3411
#print axioms searchNextOutKeep3411
end ATG.PAResearch.Z3411
