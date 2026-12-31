import RowEqual3269
import ActionUnique3269
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem workUnique3269(q b n T Z i r e W V:A.α)
    (h:RowEqual3269 A P q b n T Z i W V)
    (hi:ltP A i Z)(hz:leP A Z T)
    (hs:shapeI2997 M q b n T i W)
    (hsW:shapeI2997 M q b n T (sc M i) W)
    (hsV:shapeI2997 M q b n Z (sc M i) V)
    (hw:workI M q b n T i r e W)(hv:workI M q b n Z i r e V):
    ∀j p,ltP A j (num M 5)→leP A p Z→
    ((M).bit (headAtI M q b n T (sc M i) j p) W↔(M).bit (headAtI M q b n Z (sc M i) j p) V)∧
    (((M).bit (cellAtI M q b n T (sc M i) j p) W↔(M).bit (cellAtI M q b n Z (sc M i) j p) V)∧
    ((M).bit (sc M (cellAtI M q b n T (sc M i) j p)) W↔(M).bit (sc M (cellAtI M q b n Z (sc M i) j p)) V)):=by
  intro j p hj hp
  have hjl:=lt_le A _ _ hj
  have hjlt:ltI M j (num M 5):=(strictPA3085 A P _ _).mpr hj
  obtain ⟨old,ho,ho',new,hn,hn',wr,hwr,hwr',mv,hmv,hmv',hm,hu⟩:=hw j hjl hjlt
  obtain ⟨old',hoV,hoV',new',hnV,hnV',wr',hwrV,hwrV',mv',hmvV,hmvV',hmV,huV⟩:=hv j hjl hjlt
  obtain ⟨s,_,_,hhead⟩:=(hs.2.2 j hjl hjlt).1
  have eq:old=old':= ((hhead old ho).mp ho').trans ((hhead old' (le_trans A C _ _ _ hoV hz)).mp ((h.head j old' hj hoV).mpr hoV')).symm
  subst old'
  have eqw:wr=wr':=pairUnique3229 A P e _ wr wr' hwr' hwrV'
  have eqm:mv=mv':=pairUnique3229 A P e _ mv mv' hmv' hmvV'
  subst wr';subst mv'
  have eqn:new=new':=moveUnique3269 A P old new new' mv hm hmV
  subst new'
  constructor
  · obtain ⟨s,_,_,sh⟩:=(hsW.2.2 j hjl hjlt).1
    obtain ⟨t,_,_,th⟩:=(hsV.2.2 j hjl hjlt).1
    have eq:s=t:=((sh new hn).mp hn').symm.trans ((th new hnV).mp hnV')
    subst t
    exact (sh p (le_trans A C _ _ _ hp hz)).trans (th p hp).symm
  · by_cases he:p=old
    · exact pairBits3269 A P W V _ _ wr ((hu p (le_trans A C _ _ _ hp hz)).1 he) ((huV p hp).1 he)
    · obtain ⟨a,b'⟩:=(hu p (le_trans A C _ _ _ hp hz)).2 he
      obtain ⟨a',b''⟩:=(huV p hp).2 he
      obtain ⟨c,d⟩:=h.cell j p hj hp
      exact ⟨a.symm.trans (c.trans a'),b'.symm.trans (d.trans b'')⟩
#print axioms workUnique3269
end ATG.PAResearch.L3269
