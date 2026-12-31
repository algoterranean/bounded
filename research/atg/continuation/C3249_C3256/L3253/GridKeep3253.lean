import StaticKeep3253
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3245
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
structure GridKeep3253(q b n T target W V:A.α):Prop where
  rank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)
  row:∀i off,leP A i T→i≠target→ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) V↔
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W)
include P in
theorem gridState3253(q b n T target W V i j:A.α)(H:GridKeep3253 A P q b n T target W V)
    (hi:leP A i T)(hne:i≠target)(hj:leP A j (sc M q)):
    (M).bit (stateAtI M q b n T i j) V↔(M).bit (stateAtI M q b n T i j) W:=by
  rw [stateAddr2973 A P]
  exact H.row i j hi hne (lt_le_trans A C _ _ _ (stateOffBelow3245 A P q n T j hj)
    (by rw [widthExact2965 A P]; exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)))
include P in
theorem gridInput3253(q b n T target W V i j:A.α)(H:GridKeep3253 A P q b n T target W V)
    (hi:leP A i T)(hne:i≠target)(hj:leP A j (sc M n)):
    (M).bit (inputAtI M q b n T i j) V↔(M).bit (inputAtI M q b n T i j) W:=by
  rw [inputAddr2973 A P]
  exact H.row i _ hi hne (lt_le_trans A C _ _ _ (inputOffBelow3245 A P q n T j hj)
    (by rw [widthExact2965 A P]; exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)))
include P in
theorem gridHead3253(q b n T target W V i j p:A.α)(H:GridKeep3253 A P q b n T target W V)
    (hi:leP A i T)(hne:i≠target)(hj:ltP A j (num M 5))(hp:leP A p T):
    (M).bit (headAtI M q b n T i j p) V↔(M).bit (headAtI M q b n T i j p) W:=by
  rw [headAddress3245 A P]
  exact H.row i _ hi hne (headOffBound3245 A P q n T j p hj hp)
include P in
theorem gridCell3253(q b n T target W V i j p:A.α)(H:GridKeep3253 A P q b n T target W V)
    (hi:leP A i T)(hne:i≠target)(hj:ltP A j (num M 5))(hp:leP A p T):
    ((M).bit (cellAtI M q b n T i j p) V↔(M).bit (cellAtI M q b n T i j p) W)∧
    ((M).bit (sc M (cellAtI M q b n T i j p)) V↔(M).bit (sc M (cellAtI M q b n T i j p)) W):=by
  rw [cellLowAddress3245 A P,cellAddress3245 A P]
  exact ⟨H.row i _ hi hne (cellOffBound3245 A P q n T j p A.zero hj hp (Or.inl rfl)),
    H.row i _ hi hne (cellOffBound3245 A P q n T j p (oneA A) hj hp (Or.inr rfl))⟩
include P in
theorem gridShape3253(q b n T target W V i:A.α)
    (H:GridKeep3253 A P q b n T target W V)(hi:leP A i T)(hne:i≠target)
    (h:shapeI2997 M q b n T i W):shapeI2997 M q b n T i V:=by
  obtain ⟨⟨s,hs,hsb⟩,⟨hh,hH,hHb⟩,hWork⟩:=h
  refine ⟨⟨s,hs,fun j hj=>(gridState3253 A P q b n T target W V i j H hi hne hj).trans (hsb j hj)⟩,
    ⟨hh,hH,fun j hj=>(gridInput3253 A P q b n T target W V i j H hi hne hj).trans (hHb j hj)⟩,?_⟩
  intro j hj hj'
  have hJ:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
  obtain ⟨⟨p,hpi,hpT,hPb⟩,hc⟩:=hWork j hj hj'
  refine ⟨⟨p,hpi,hpT,fun r hr=>(gridHead3253 A P q b n T target W V i j r H hi hne hJ hr).trans (hPb r hr)⟩,?_⟩
  intro r hr
  obtain ⟨v,hv,hpair⟩:=hc r hr
  obtain ⟨h0,h1⟩:=gridCell3253 A P q b n T target W V i j r H hi hne hJ hr
  exact ⟨v,hv,(pairTransport3245 A P W V _ _ v h0.symm h1.symm).mp hpair⟩
include P in
theorem gridInit3253(q b n T target W V e F:A.α)(H:GridKeep3253 A P q b n T target W V)(hne:A.zero≠target)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .decision 0)):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (dynInitial .decision 0):=by
  have h:initialI3029 M q b n T W:=(initialExact3029 M q b n T e W F).mp h
  apply (initialExact3029 M q b n T e V F).mpr
  have hz:leP A A.zero T:=zero_le A C _
  have hq:leP A A.zero (sc M q):=zero_le A C _
  have hn:leP A A.zero (sc M n):=zero_le A C _
  refine ⟨(gridState3253 A P q b n T target W V A.zero A.zero H hz hne hq).mpr h.1,
    (gridInput3253 A P q b n T target W V A.zero A.zero H hz hne hn).mpr h.2.1,?_⟩
  intro j hj hj'
  have hj'':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
  refine ⟨(gridHead3253 A P q b n T target W V A.zero j A.zero H hz hne hj'' hz).mpr (h.2.2 j hj hj').1,?_⟩
  intro p hp
  obtain ⟨h0,h1⟩:=gridCell3253 A P q b n T target W V A.zero j p H hz hne hj'' hp
  exact (pairTransport3245 A P W V _ _ A.zero h0.symm h1.symm).mp ((h.2.2 j hj hj').2 p hp)
#print axioms gridState3253
#print axioms gridInput3253
#print axioms gridHead3253
#print axioms gridCell3253
#print axioms gridShape3253
#print axioms gridInit3253
end ATG.PAResearch.L3253
