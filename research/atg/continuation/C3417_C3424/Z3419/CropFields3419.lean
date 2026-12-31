import SearchTraceUnique3411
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

-- T is the original horizon, Z is the retained part, all bits have
-- the genuine different physical geometry, V at Z iff W at T.
structure SearchCropSame3419(q b n T Z i W V:A.α):Prop where
  state:∀j,leP A j (sc M q)→((M).bit (sStateAt M q b n Z i j) V↔(M).bit (sStateAt M q b n T i j) W)
  input:∀j,leP A j (sc M n)→((M).bit (sInputAt M q b n Z i j) V↔(M).bit (sInputAt M q b n T i j) W)
  head:∀j p,ltP A j (num M 2)→leP A p Z→((M).bit (sHeadAt M q b n Z i j p) V↔(M).bit (sHeadAt M q b n T i j p) W)
  cell:∀j p,ltP A j (num M 2)→leP A p Z→
    ((M).bit (sCellAt M q b n Z i j p) V↔(M).bit (sCellAt M q b n T i j p) W)∧
    ((M).bit (sc M (sCellAt M q b n Z i j p)) V↔(M).bit (sc M (sCellAt M q b n T i j p)) W)
  len:∀j,leP A j Z→((M).bit (sOutLen M q b n Z i j) V↔(M).bit (sOutLen M q b n T i j) W)
  out:∀j,leP A j Z→((M).bit (sOutBit M q b n Z i j) V↔(M).bit (sOutBit M q b n T i j) W)

include P in
theorem searchHeadWithin3419(q b n T Z i W j p:A.α)
    (h:sShape M q b n T i W)(hi:leP A i Z)(hj:ltP A j (num M 2))
    (hp:leP A p T)(hb:(M).bit (sHeadAt M q b n T i j p) W):leP A p Z:=by
  obtain ⟨x,hxi,hxT,hhot⟩:=(h.2.2.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  have he:p=x:=(hhot p hp).mp hb
  exact he.symm ▸ le_trans A C _ _ _ hxi hi

include P in
theorem searchLenWithin3419(q b n T Z i W l:A.α)
    (h:sShape M q b n T i W)(hi:leP A i Z)
    (hl:leP A l T)(hb:(M).bit (sOutLen M q b n T i l) W):leP A l Z:=by
  obtain ⟨x,hxi,hxT,hhot,_⟩:=h.2.2.2
  have he:l=x:=(hhot l hl).mp hb
  exact he.symm ▸ le_trans A C _ _ _ hxi hi

include P in
theorem searchCropOutputTail3419(q b n T Z i W l:A.α)
    (h:sShape M q b n T i W)(hi:leP A i Z)(hl:leP A l T)(hz:leP A Z l):
    ¬(M).bit (sOutBit M q b n T i l) W:=by
  obtain ⟨x,hxi,hxT,hhot,htail⟩:=h.2.2.2
  exact htail l hl (le_trans A C _ _ _ hxi (le_trans A C _ _ _ hi hz))

include P in
theorem searchCropShape3419(q b n T Z i W V:A.α)(hz:leP A Z T)(hi:leP A i Z)
    (S:SearchCropSame3419 A P q b n T Z i W V)(h:sShape M q b n T i W):
    sShape M q b n Z i V:=by
  obtain ⟨⟨s,hs,hS⟩,⟨p,hp,hP⟩,hwork,⟨l,hli,hlT,hL,hTail⟩⟩:=h
  have hlZ:=le_trans A C _ _ _ hli hi
  refine ⟨⟨s,hs,fun j hj=>(S.state j hj).trans (hS j hj)⟩,
    ⟨p,hp,fun j hj=>(S.input j hj).trans (hP j hj)⟩,?_,
    ⟨l,hli,hlZ,fun j hj=>(S.len j hj).trans (hL j (le_trans A C _ _ _ hj hz)),
      fun j hj hjl hb=>hTail j (le_trans A C _ _ _ hj hz) hjl ((S.out j hj).mp hb)⟩⟩
  intro j hj hj'
  have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj'
  obtain ⟨⟨x,hxi,hxT,hX⟩,hc⟩:=hwork j hj hj'
  refine ⟨⟨x,hxi,le_trans A C _ _ _ hxi hi,fun y hy=>(S.head j y hJ hy).trans (hX y (le_trans A C _ _ _ hy hz))⟩,?_⟩
  intro y hy
  obtain ⟨v,hv,hv'⟩:=hc y (le_trans A C _ _ _ hy hz)
  obtain ⟨h0,h1⟩:=S.cell j y hJ hy
  exact ⟨v,hv,(pairTransport3245 A P V W _ _ v h0 h1).mpr hv'⟩

include P in
theorem searchCropInit3419(q b n T Z e W V F:A.α)(hz:leP A Z T)
    (S:SearchCropSame3419 A P q b n T Z A.zero W V)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0)):
    Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (dynInitial .search 0):=by
  have hh:SearchInitI A P q b n T W:=(searchInitExact3411 A P q b n T e W F).mp h
  apply (searchInitExact3411 A P q b n Z e V F).mpr
  have h0:leP A A.zero Z:=zero_le A C _
  refine ⟨(S.state _ (zero_le A C _)).mpr hh.1,(S.input _ (zero_le A C _)).mpr hh.2.1,?_,
    (S.len _ h0).mpr hh.2.2.2⟩
  intro j hj hj'
  have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj'
  obtain ⟨hhead,hcell⟩:=hh.2.2.1 j hj hj'
  refine ⟨(S.head j A.zero hJ h0).mpr hhead,?_⟩
  intro p hp
  obtain ⟨a,b⟩:=S.cell j p hJ hp
  exact (pairTransport3245 A P V W _ _ A.zero a b).mpr (hcell p (le_trans A C _ _ _ hp hz))

#print axioms searchHeadWithin3419
#print axioms searchLenWithin3419
#print axioms searchCropOutputTail3419
#print axioms searchCropShape3419
#print axioms searchCropInit3419
end ATG.PAResearch.Z3419
