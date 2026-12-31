import SearchKeep3404
import Freeze3237
namespace ATG.PAResearch.D3404
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3379 ATG.PAResearch.L3237
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem searchShapeKeep3404(q b n T i k W V:A.α)(h:sShape M q b n T i W)(hk:leP A i k)
    (S:SearchSame3404 A P q b n T i k W V):sShape M q b n T k V:=by
  obtain ⟨⟨s,hs,hS⟩,⟨h,hh,hH⟩,hWork,⟨l,hli,hl,hL,hTail⟩⟩:=h
  refine ⟨⟨s,hs,fun j hj=>(S.state j hj).trans (hS j hj)⟩,
    ⟨h,hh,fun j hj=>(S.input j hj).trans (hH j hj)⟩,?_,⟨l,le_trans A C _ _ _ hli hk,hl,?_,?_⟩⟩
  · intro j hj hj'
    have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj'
    obtain ⟨⟨p,hpi,hpT,hPb⟩,hc⟩:=hWork j hj hj'
    refine ⟨⟨p,le_trans A C _ _ _ hpi hk,hpT,fun r hr=>(S.head j r hJ hr).trans (hPb r hr)⟩,?_⟩
    intro r hr
    obtain ⟨v,hv,hp⟩:=hc r hr
    obtain ⟨h0,h1⟩:=S.cell j r hJ hr
    exact ⟨v,hv,(pairTransport3245 A P V W _ _ v h0 h1).mpr hp⟩
  · intro j hj;exact (S.len j hj).trans (hL j hj)
  · intro j hj hjl hv;exact hTail j hj hjl ((S.out j hj).mp hv)
include P in
theorem searchFreeze3404(q b n T i e W F s:A.α)(h:SearchPrefix3399 A P q b n T i e W F)
    (hi:ltP A i T)(hs:leP A s (sc M q))(ht:leP A q s)
    (hb:(M).bit (sStateAt M q b n T i s) W):
    ∃V,(M).length V=sc M (searchArea3399 A P q b n T)∧
      SearchKeep3404 A P q b n T (A.succ i) W V∧
      sShape M q b n T (A.succ i) V∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (staticFormula .search)∧
      sStep M q b n T i e V F:=by
  let base:=rankSize2965 A P q b
  let width:=sRowSize M q n T
  obtain ⟨V,hV,hRank,hRows⟩:=patchWholeRow3237 A P copyRowD3237 base width (A.succ T) (A.succ i) W
    (copyParams3237 A base width i W)
  have hV':(M).length V=sc M (searchArea3399 A P q b n T):=by
    unfold searchArea3399;rw [scEq3005 A P,scEq3005 A P];exact hV
  have keep(r off:A.α)(hr:leP A r T)(hne:r≠A.succ i)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width r off) V↔(M).bit (rowAddr2965 A base width r off) W:=by
    have hh:=hRows r off ((lt_succ_le A C _ _).mpr hr) hoff
    simpa [hne] using hh
  have hsi:leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  have hne:i≠A.succ i:=by intro he;have hh:=lt_self_succ A C i;rw [←he] at hh;exact lt_irrefl A C i hh
  have sameOld(off:A.α)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width (A.succ i) off) V↔(M).bit (rowAddr2965 A base width i off) W:=by
    have hh:=hRows (A.succ i) off ((lt_succ_le A C _ _).mpr hsi) hoff
    have hh':((M).bit (rowAddr2965 A base width (A.succ i) off) V↔
          feval E (Arithmetic.push off (Arithmetic.push (A.succ i) (copyParams3237 A base width i W))) copyRowD3237):=by
      simpa using hh
    exact hh'.trans (copyRowExact3237 A P base width i (A.succ i) off W)
  have oldSame:=searchSame3404 A P q b n T i i W V (fun off ho=>keep i off (lt_le A _ _ hi) hne ho)
  have newSame:=searchSame3404 A P q b n T i (A.succ i) W V sameOld
  have hvShape:=searchShapeKeep3404 A P q b n T i (A.succ i) W V (h.shape i (le_refl A C _)) (lt_le A _ _ (lt_self_succ A C i)) newSame
  have hvStatic:=searchStaticKeep3404 A P q b n T e W V F h.static
    (by rw [hV];exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))) hRank
  refine ⟨V,hV',⟨hRank,keep⟩,hvShape,hvStatic,?_⟩
  refine ⟨s,hs,(oldSame.state s hs).mpr hb,fun h=>False.elim (lt_not_le A C _ _ ((strictPA3085 A P _ _).mp h) ht),?_⟩
  intro _ j _ hj
  have hw:ltP A j width:=(strictPA3085 A P _ _).mp hj
  rw [scEq3005 A P]
  exact (keep i j (lt_le A _ _ hi) hne hw).trans (sameOld j hw).symm
#print axioms searchShapeKeep3404
#print axioms searchFreeze3404
end ATG.PAResearch.D3404
