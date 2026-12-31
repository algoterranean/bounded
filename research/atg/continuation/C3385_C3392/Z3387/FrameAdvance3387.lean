import SearchFrame3387
namespace ATG.PAResearch.Z3387
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem searchChosenWork(q b n T i r e W j k wr mv:A.α)
    (hj:ltP A j (num M 2))(hShape:sShape M q b n T i W)
    (hWork:sNextWork M q b n T i r e W)
    (hk:leP A k T)(hb:(M).bit (sHeadAt M q b n T i j k) W)
    (hw:pairAtI M e (sAction M q b r j) wr)
    (hm:pairAtI M e (sAction M q b r ((M).add (sc M (num M 2)) j)) mv):
    ∃new,leP A new T∧(M).bit (sHeadAt M q b n T (sc M i) j new) W∧
      moveI M k new mv∧sWorkUpdate M q b n T i j k wr W:=by
  obtain ⟨old,ho,hob,new,hn,hnb,a,ha,hab,mv',hmv,hmvb,hmove,hu⟩:=
    hWork j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  have he:old=k:=((hp old ho).mp hob).trans ((hp k hk).mp hb).symm
  subst old
  have ha':a=wr:=pairUnique3229 A P e _ _ _ hab hw
  have hm':mv'=mv:=pairUnique3229 A P e _ _ _ hmvb hm
  subst a;subst mv'
  exact ⟨new,hn,hnb,hmove,hu⟩

include P in
theorem searchFrameAdvance(q b n T i r e W s s' ip ip' im:A.α)
    (H H' wr mv:A.α→A.α)(V V':A.α→A.α→A.α)
    (hFrame:SFrame A P q b n T i s ip W H V)
    (hShape:sShape M q b n T i W)
    (hState:(M).bit (sStateAt M q b n T (sc M i) s') W)
    (hInput:sNextInput M q b n T i r ip e W)
    (hIAct:pairAtI M e (sAction M q b r (num M 2)) im)
    (hIMove:inputMoveI M ip ip' im (sc M n))
    (hWork:sNextWork M q b n T i r e W)
    (hWr:∀j,ltP A j (num M 2)→pairAtI M e (sAction M q b r j) (wr j))
    (hMv:∀j,ltP A j (num M 2)→pairAtI M e (sAction M q b r ((M).add (sc M (num M 2)) j)) (mv j))
    (hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (mv j))
    (hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=H j→V' j p=wr j)∧(p≠H j→V' j p=V j p)):
    SFrame A P q b n T (sc M i) s' ip' W H' V':=by
  obtain ⟨act,hact,hactB,new,hnew,hnewB,hmove⟩:=hInput
  have he:act=im:=pairUnique3229 A P e _ _ _ hactB hIAct
  subst act
  have hnew0:new=ip':=inputMoveUnique3269 A P ip new ip' im (sc M n) hmove hIMove
  subst new
  refine ⟨hState,hnewB,?_⟩
  intro j hj
  obtain ⟨ho,hob,hCells⟩:=hFrame.2.2 j hj
  obtain ⟨new,hn,hnb,hm,hu⟩:=searchChosenWork A P q b n T i r e W j (H j) (wr j) (mv j)
    hj hShape hWork ho hob (hWr j hj) (hMv j hj)
  have hEq:new=H' j:=moveUnique3269 A P _ _ _ _ hm (hHead j hj)
  subst new
  refine ⟨hn,hnb,?_⟩
  intro p hp
  by_cases he:p=H j
  · rw [(hNew j p hj hp).1 he];exact (hu p hp).1 he
  · rw [(hNew j p hj hp).2 he]
    have hh:=(hu p hp).2 he
    exact (pairTransport3245 A P W W _ _ (V j p) hh.1 hh.2).mp (hCells p hp)

#print axioms searchChosenWork
#print axioms searchFrameAdvance
end ATG.PAResearch.Z3387
