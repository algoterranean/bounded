import CropFields3419
namespace ATG.PAResearch.Z3419
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3269
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.Z3411
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem searchCropRead3419(q b n T Z i W V j a:A.α)
    (hz:leP A Z T)(hi:leP A i Z)(hs:sShape M q b n T i W)
    (S:SearchCropSame3419 A P q b n T Z i W V)
    (hj:ltP A j (num M 2))(h:sRead M q b n T i j a W):sRead M q b n Z i j a V:=by
  obtain ⟨p,hp,hhead,hpair⟩:=h
  have hpZ:=searchHeadWithin3419 A P q b n T Z i W j p hs hi hj hp hhead
  obtain ⟨h0,h1⟩:=S.cell j p hj hpZ
  exact ⟨p,hpZ,(S.head j p hj hpZ).mpr hhead,
    (pairTransport3245 A P V W _ _ a h0 h1).mpr hpair⟩

include P in
theorem searchCropStateUnique3419(q b n T Z i r e W V:A.α)
    (hRW:RankLocal3229 A P q b W)(hRV:RankLocal3229 A P q b V)
    (hSW:sShape M q b n T (sc M i) W)(hSV:sShape M q b n Z (sc M i) V)
    (hW:sNextState M q b n T i r e W)(hV:sNextState M q b n Z i r e V):
    ∀j,leP A j (sc M q)→((M).bit (sStateAt M q b n Z (sc M i) j) V↔(M).bit (sStateAt M q b n T (sc M i) j) W):=by
  obtain ⟨s,hs,hS,hR⟩:=hW
  obtain ⟨t,ht,hT,hR'⟩:=hV
  have hs':leP A s (A.succ q):=by rwa [←scEq3005 A P]
  have ht':leP A t (A.succ q):=by rwa [←scEq3005 A P]
  have hh:=rankCopies3237 A P W V q b t hRW hRV ht'
  have he:s=t:=rankInject3229 A P W q b hRW s t hs' ht' (fun j hj=>
    (hR j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).symm.trans
      ((hR' j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).trans (hh j hj).symm))
  exact shapeHot3269 A P _ _ _ _ _ ht hs hSV.1 hSW.1 hT hS he.symm

include P in
theorem searchCropInputUnique3419(q b n T Z i r h e W V:A.α)
    (hSW:sShape M q b n T (sc M i) W)(hSV:sShape M q b n Z (sc M i) V)
    (hW:sNextInput M q b n T i r h e W)(hV:sNextInput M q b n Z i r h e V):
    ∀j,leP A j (sc M n)→((M).bit (sInputAt M q b n Z (sc M i) j) V↔(M).bit (sInputAt M q b n T (sc M i) j) W):=by
  obtain ⟨a,ha,hA,new,hn,hN,hm⟩:=hW
  obtain ⟨a',ha',hA',new',hn',hN',hm'⟩:=hV
  have he:=pairUnique3229 A P e _ a a' hA hA'
  subst a'
  have eqnew:=inputMoveUnique3269 A P h new new' a (sc M n) hm hm'
  exact shapeHot3269 A P _ _ _ _ _ hn' hn hSV.2.1 hSW.2.1 hN' hN eqnew.symm

include P in
theorem searchCropWorkUnique3419(q b n T Z i r e W V:A.α)
    (hz:leP A Z T)(S:SearchCropSame3419 A P q b n T Z i W V)(hs:sShape M q b n T i W)
    (hsW:sShape M q b n T (sc M i) W)(hsV:sShape M q b n Z (sc M i) V)
    (hw:sNextWork M q b n T i r e W)(hv:sNextWork M q b n Z i r e V):
    ∀j p,ltP A j (num M 2)→leP A p Z→
    ((M).bit (sHeadAt M q b n Z (sc M i) j p) V↔(M).bit (sHeadAt M q b n T (sc M i) j p) W)∧
    (((M).bit (sCellAt M q b n Z (sc M i) j p) V↔(M).bit (sCellAt M q b n T (sc M i) j p) W)∧
    ((M).bit (sc M (sCellAt M q b n Z (sc M i) j p)) V↔(M).bit (sc M (sCellAt M q b n T (sc M i) j p)) W)):=by
  intro j p hj hp
  have hpT:=le_trans A C _ _ _ hp hz
  have hjl:=lt_le A _ _ hj
  have hjlt:ltI M j (num M 2):=(strictPA3085 A P _ _).mpr hj
  obtain ⟨old,ho,ho',new,hn,hn',wr,hwr,hwr',mv,hmv,hmv',hm,hu⟩:=hw j hjl hjlt
  obtain ⟨old',hoV,hoV',new',hnV,hnV',wr',hwrV,hwrV',mv',hmvV,hmvV',hmV,huV⟩:=hv j hjl hjlt
  obtain ⟨s,_,_,hhead⟩:=(hs.2.2.1 j hjl hjlt).1
  have eq:old=old':=((hhead old ho).mp ho').trans ((hhead old' (le_trans A C _ _ _ hoV hz)).mp ((S.head j old' hj hoV).mp hoV')).symm
  subst old'
  have eqw:wr=wr':=pairUnique3229 A P e _ wr wr' hwr' hwrV'
  have eqm:mv=mv':=pairUnique3229 A P e _ mv mv' hmv' hmvV'
  subst wr';subst mv'
  have eqn:new=new':=moveUnique3269 A P old new new' mv hm hmV
  subst new'
  constructor
  · obtain ⟨s,_,_,sh⟩:=(hsW.2.2.1 j hjl hjlt).1
    obtain ⟨t,_,_,th⟩:=(hsV.2.2.1 j hjl hjlt).1
    have eq:s=t:=((sh new hn).mp hn').symm.trans ((th new hnV).mp hnV')
    subst t
    exact (th p hp).trans (sh p hpT).symm
  · by_cases he:p=old
    · exact pairBits3269 A P V W _ _ wr ((huV p hp).1 he) ((hu p hpT).1 he)
    · obtain ⟨a,b'⟩:=(hu p hpT).2 he
      obtain ⟨a',b''⟩:=(huV p hp).2 he
      obtain ⟨c,d⟩:=S.cell j p hj hp
      exact ⟨a'.symm.trans (c.trans a),b''.symm.trans (d.trans b')⟩

#print axioms searchCropRead3419
#print axioms searchCropStateUnique3419
#print axioms searchCropInputUnique3419
#print axioms searchCropWorkUnique3419
end ATG.PAResearch.Z3419
