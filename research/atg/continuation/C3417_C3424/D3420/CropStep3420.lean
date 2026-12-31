import CropFields3419
import FirstSearch3420
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.Z3379 ATG.PAResearch.D3404 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3419 ATG.PAResearch.D3412
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem cropSearchRead3420(q b n T Z i j a U V:A.α)
    (S:SearchCropSame3419 A P q b n T Z i U V)
    (hi:leP A i Z)(hs:sShape M q b n T i U)(hj:ltP A j (num M 2)):
    sRead M q b n T i j a U→sRead M q b n Z i j a V:=by
  rintro ⟨p,hp,hh,hpair⟩
  have hpZ:=searchHeadWithin3419 A P q b n T Z i U j p hs hi hj hp hh
  obtain ⟨h0,h1⟩:=S.cell j p hj hpZ
  exact ⟨p,hpZ,(S.head j p hj hpZ).mpr hh,(pairTransport3245 A P V U _ _ a h0 h1).mpr hpair⟩

include P in
theorem cropSearchWork3420(q b n T Z i r e U V:A.α)
    (S:SearchCropSame3419 A P q b n T Z i U V)
    (S':SearchCropSame3419 A P q b n T Z (sc M i) U V)
    (hi:leP A i Z)(hi':leP A (sc M i) Z)(hZ:leP A Z T)
    (hs:sShape M q b n T i U)(hs':sShape M q b n T (sc M i) U):
    sNextWork M q b n T i r e U→sNextWork M q b n Z i r e V:=by
  intro hw j hj hjlt
  obtain ⟨old,hold,hh,new,hnew,hh',wr,hwr,hwrb,mv,hmv,hmvb,hm,hu⟩:=hw j hj hjlt
  have hj':ltP A j (num M 2):=(strictPA3085 A P _ _).mp hjlt
  have ho:=searchHeadWithin3419 A P q b n T Z i U j old hs hi hj' hold hh
  have hn:=searchHeadWithin3419 A P q b n T Z (sc M i) U j new hs' hi' hj' hnew hh'
  refine ⟨old,ho,(S.head j old hj' ho).mpr hh,new,hn,(S'.head j new hj' hn).mpr hh',wr,hwr,hwrb,mv,hmv,hmvb,hm,?_⟩
  intro p hp
  obtain ⟨hwr',hrest⟩:=hu p (le_trans A C _ _ _ hp hZ)
  obtain ⟨h0,h1⟩:=S.cell j p hj' hp
  obtain ⟨h0',h1'⟩:=S'.cell j p hj' hp
  exact ⟨fun he=>(pairTransport3245 A P V U _ _ wr h0' h1').mpr (hwr' he),
    fun he=>⟨h0.trans ((hrest he).1.trans h0'.symm),h1.trans ((hrest he).2.trans h1'.symm)⟩⟩

include P in
theorem cropSearchOut3420(q b n T Z i r e U V:A.α)
    (S:SearchCropSame3419 A P q b n T Z i U V)
    (S':SearchCropSame3419 A P q b n T Z (sc M i) U V)
    (hi:leP A i Z)(hi':leP A (sc M i) Z)(hZ:leP A Z T)
    (hs:sShape M q b n T i U)(hs':sShape M q b n T (sc M i) U):
    sNextOut M q b n T i r e U→sNextOut M q b n Z i r e V:=by
  rintro ⟨old,ho,hob,new,hn,hnb,act,ha,hab,hm,hprev⟩
  have hoZ:=searchLenWithin3419 A P q b n T Z i U old hs hi ho hob
  have hnZ:=searchLenWithin3419 A P q b n T Z (sc M i) U new hs' hi' hn hnb
  refine ⟨old,hoZ,(S.len old hoZ).mpr hob,new,hnZ,(S'.len new hnZ).mpr hnb,act,ha,hab,?_,?_⟩
  · rcases hm with ⟨ha,hn⟩|⟨ha,hn,hv⟩
    · exact Or.inl ⟨ha,hn⟩
    · exact Or.inr ⟨ha,hn,(S'.out old hoZ).trans hv⟩
  · intro p hp hlt
    exact (S.out p hp).trans ((hprev p (le_trans A C _ _ _ hp hZ) hlt).trans (S'.out p hp).symm)

include P in
theorem cropSearchLive3420(q b n T Z i s e U V F:A.α)
    (S:SearchCropSame3419 A P q b n T Z i U V)
    (S':SearchCropSame3419 A P q b n T Z (sc M i) U V)
    (rank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a U))
    (hi:leP A i Z)(hi':leP A (sc M i) Z)(hZ:leP A Z T)
    (hs:sShape M q b n T i U)(hs':sShape M q b n T (sc M i) U):
    sLive M q b n T i s e U F→sLive M q b n Z i s e V F:=by
  rintro ⟨h,hh,hbit,a,ha,his,w0,hw0,w1,hw1,⟨r0,r1⟩,hnext,hni,hwork,hout⟩
  let r:=sScanRow M s a w0 w1
  have jb(k:Nat)(hk:k<2):ltP A (num M k) (num M 2):=by
    rw [numSucc2973 A P 1];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  refine ⟨h,hh,(S.input h hh).mpr hbit,a,ha,his,w0,hw0,w1,hw1,
      ⟨cropSearchRead3420 A P q b n T Z i _ _ U V S hi hs (jb 0 (by decide)) r0,
      cropSearchRead3420 A P q b n T Z i _ _ U V S hi hs (jb 1 (by decide)) r1⟩,?_,?_,
      cropSearchWork3420 A P q b n T Z i r e U V S S' hi hi' hZ hs hs' hwork,
      cropSearchOut3420 A P q b n T Z i r e U V S S' hi hi' hZ hs hs' hout⟩
  · obtain ⟨z,hz,hb,hrank⟩:=hnext
    refine ⟨z,hz,(S'.state z hz).mpr hb,?_⟩
    intro j hj hlt
    exact (hrank j hj hlt).trans ((rank _ (rankOffset3253 A P q b z j (by rw [←scEq3005 A P];exact hz) ((strictPA3085 A P _ _).mp hlt))).symm)
  · obtain ⟨im,him,hib,p,hp,hbit,hm⟩:=hni
    exact ⟨im,him,hib,p,hp,(S'.input p hp).mpr hbit,hm⟩

include P in
theorem cropSearchStep3420(q b n T Z i e U V F:A.α)
    (S:SearchCropSame3419 A P q b n T Z i U V)
    (S':SearchCropSame3419 A P q b n T Z (sc M i) U V)
    (rank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a U))
    (hi:ltP A i Z)(hZ:leP A Z T)(hs:sShape M q b n T i U)(hs':sShape M q b n T (sc M i) U)
    (hlive:LiveAt3412 A P q b n T U i)
    (hstep:sStep M q b n T i e U F):sStep M q b n Z i e V F:=by
  have h0:leP A i Z:=lt_le A _ _ hi
  have h1:leP A (sc M i) Z:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
  obtain ⟨s,hsb,hstate,hgo,hfreeze⟩:=hstep
  have hlt:ltP A s q:=by
    by_contra hn
    have hqs:=not_lt_le A C _ _ hn
    have he:leP A s (A.succ q):=by rw [←scEq3005 A P];exact hsb
    rcases (le_lt_or_eq A C _ _).mp he with hlt'|he'
    · have hsq:leP A s q:=(lt_succ_le A C _ _).mp hlt'
      have heq:s=q:=le_antisymm A C _ _ hsq hqs
      exact hlive.1 (heq ▸ hstate)
    · have heq:s=sc M q:=by rw [scEq3005 A P];exact he'
      exact hlive.2 (heq ▸ hstate)
  exact ⟨s,hsb,(S.state s hsb).mpr hstate,
    fun ht=>cropSearchLive3420 A P q b n T Z i s e U V F S S' rank h0 h1 hZ hs hs' (hgo ht),
    fun ht=>False.elim (lt_not_le A C _ _ hlt ht)⟩
#print axioms cropSearchRead3420
#print axioms cropSearchWork3420
#print axioms cropSearchOut3420
#print axioms cropSearchLive3420
#print axioms cropSearchStep3420
end ATG.PAResearch.D3420
