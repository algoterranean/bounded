import WorkBody3412
import SearchFreeze3404
import OutStep3407
namespace ATG.PAResearch.D3412
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (beta)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Same conclusion as actual terminal freeze: a new marked history with
-- every other row and rank/header retained, exact successor shape,
-- actual static machine and literal step at the old row.
include P in
theorem searchLive3412(q b n T i e W F s:A.α)
    (h:SearchPrefix3399 A P q b n T i e W F)
    (hi:ltP A i T)(hLive:ltP A s q)
    (hState:(M).bit (sStateAt M q b n T i s) W):
    ∃V,(M).length V=sc M (searchArea3399 A P q b n T)∧
      SearchKeep3404 A P q b n T (A.succ i) W V∧
      sShape M q b n T (A.succ i) V∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (staticFormula .search)∧
      sStep M q b n T i e V F:=by
  have hShape:=h.shape i (le_refl A C _)
  have hStatic:Eval M (fun j=>if j=0 then q else b) (fun j=>if j=0 then e else W) (staticFormula .search):=h.static
  obtain ⟨hh,a,w0,w1,nextS,act,nextH,oldL,newL,outAct,hhb,hhead,ha,his,h0,r0,h1,r1,hS,hactB,hact,hH,hm,hplan,hli,hlT,hhot,hOutB,hOutBit,hMotion,hnewi,hnewT⟩:=
    searchLivePlan3407 A P q b n T i e W F s hStatic hShape hi hLive
  let r:=sScanRow M s a w0 w1
  obtain ⟨oa,ob,na,nb,wa,wb,hp⟩:=plansTwo3412 A P q b n T i r e W hplan
  have hPa:PaidWorkPlan3412 A P q b n T i r e W oa ob na nb wa wb:=hp
  have htarget:leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  have hsB:leP A nextS (sc M q):=by rw [scEq3005 A P];exact hS.1
  obtain ⟨V,H⟩:=packSearchFields3404 A P q b n T i (A.succ i) W nextS nextH oa ob na nb wa wb oldL newL outAct htarget hsB hH hnewT
  have hiT:leP A i T:=lt_le A _ _ hi
  have hne:i≠A.succ i:=by intro he;have hh:=lt_self_succ A C i;rw [←he] at hh;exact lt_irrefl A C _ hh
  have oldSame:SearchSame3404 A P q b n T i i W V:=
    searchSame3404 A P q b n T i i W V (fun off ho=>H.keep.row i off hiT hne ho)
  have oldShapeV:=searchShapeKeep3404 A P q b n T i i W V hShape (le_refl A C _) oldSame
  have jb(k:Nat)(hk:k<2):ltP A (num M k) (num M 2):=by
    rw [numSucc2973 A P 1];exact (lt_succ_le A C _ _).mpr (numMono2965 A P k 1 (by omega))
  have r0':sRead M q b n T i (num M 0) w0 V:=searchReadKeep3412 A P q b n T i W V _ _ oldSame (jb 0 (by decide)) r0
  have r1':sRead M q b n T i (num M 1) w1 V:=searchReadKeep3412 A P q b n T i W V _ _ oldSame (jb 1 (by decide)) r1
  have hbS:leP A s (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hLive) (add_ge_left A _ _)
  have hwork:=packedWorkShape3412 A P q b n T i r e W V nextS nextH oa ob na nb wa wb oldL newL outAct H hPa hShape
  have hnextwork:=packedNextWork3412 A P q b n T i r e W V nextS nextH oa ob na nb wa wb oldL newL outAct H hPa oldSame
  have hOutLen(p:A.α)(hP:leP A p T):
      ((M).bit (sOutLen M q b n T (sc M i) p) V↔p=newL):=by
    rw [scEq3005 A P];exact H.outLen p hP
  have hOutWord(p:A.α)(hP:leP A p T):
      ((M).bit (sOutBit M q b n T (sc M i) p) V↔
        (ltP A p oldL∧(M).bit (sOutBit M q b n T i p) V)∨(p=oldL∧outAct=num M 2)):=by
    rw [scEq3005 A P]
    exact (H.outBit p hP).trans (or_congr (and_congr Iff.rfl (oldSame.out p hP).symm) Iff.rfl)
  obtain ⟨outShape,outStep⟩:=outPackedStep3407 A P q b n T i r e V oldL newL outAct hi
     oldShapeV.2.2.2 hlT ((oldSame.len oldL hlT).mpr hhot) hnewT hMotion hOutB hOutBit hOutLen hOutWord
  have hTarget:sShape M q b n T (A.succ i) V:=by
    refine ⟨⟨nextS,hsB,H.state⟩,⟨nextH,hH,H.input⟩,hwork,?_⟩
    rwa [scEq3005 A P] at outShape
  have hRankLen:leP A (rankSize2965 A P q b) ((M).length V):=by
    rw [H.len,scEq3005 A P]
    change leP A (rankSize2965 A P q b) (A.succ (A.add (rankSize2965 A P q b) _))
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hStat:=searchStaticKeep3404 A P q b n T e W V F h.static hRankLen H.keep.rank
  refine ⟨V,H.len,H.keep,hTarget,hStat,?_⟩
  refine ⟨s,hbS,(oldSame.state s hbS).mpr hState,?_,fun h=>False.elim (lt_not_le A C _ _ hLive h)⟩
  intro _
  refine ⟨hh,hhb,(oldSame.input hh hhb).mpr hhead,a,ha,his,w0,h0,w1,h1,⟨r0',r1'⟩,?_,?_,hnextwork,outStep⟩
  · refine ⟨nextS,hsB,?_,?_⟩
    · rw [scEq3005 A P];exact (H.state nextS hsB).mpr rfl
    · intro j _ hj
      have hj':ltP A j b:=(strictPA3085 A P _ _).mp hj
      exact (hS.2 j hj').trans ((H.keep.rank _ (rankOffset3253 A P q b nextS j hS.1 hj')).symm)
  · refine ⟨act,hactB,hact,nextH,hH,?_,hm⟩
    rw [scEq3005 A P];exact (H.input nextH hH).mpr rfl
#print axioms searchLive3412
end ATG.PAResearch.D3412
