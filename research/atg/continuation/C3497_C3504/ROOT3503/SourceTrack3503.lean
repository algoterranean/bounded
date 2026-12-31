import TerminalUnique3269
import FrozenBridge3468
import QueryPolynomial3503
namespace ATG.PAResearch.ROOT3503
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact three-way mathematical movement relation of one historical
-- original source work head, including clamped left at zero.
include P in
theorem sourceMoveCases3503(old new mv:A.α)(h:moveI M old new mv):
 (mv=A.zero∧((old=A.zero∧new=A.zero)∨old=A.succ new))∨
 (mv=oneA A∧old=new)∨(mv=num M 2∧new=A.succ old):=by
 unfold moveI at h
 rw [scEq3005 A P,scEq3005 A P] at h
 exact h

include P in
theorem sourceMoveBound3503(old new mv:A.α)(h:moveI M old new mv):
 leP A new (A.succ old):=by
 rcases sourceMoveCases3503 A P old new mv h with ⟨_,⟨rfl,rfl⟩|he⟩|⟨_,rfl⟩|⟨_,rfl⟩
 · exact zero_le A C _
 · rw [he]
   exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _))
 · exact lt_le A _ _ (lt_self_succ A C _)
 · exact le_refl A C _

-- Cell relation explicitly in the original source packed numeric word,
-- not an inferred wrapper cell or external transition oracle.
include P in
theorem sourceCellUpdate3503(q b n T i j old wr W x v:A.α)
 (h:workUpdateI M q b n T i j old wr W)(hx:leP A x T)
 (hv:pairAtI M W (cellAtI M q b n T i j x) v):
 pairAtI M W (cellAtI M q b n T (sc M i) j x) (if x=old then wr else v):=by
 classical
 by_cases he:x=old
 · rw [if_pos he];exact (h x hx).1 he
 · rw [if_neg he]
   obtain ⟨h0,h1⟩:=(h x hx).2 he
   unfold pairAtI at hv ⊢
   rw [←h0,←h1]
   exact hv

-- Selected work-track packet exact to genuine original source row.
-- Slot numbers and actual write/advance fields are the historical ones.
include P in
theorem selectedWorkTrack3503(q b n T i rid E W j:A.α)
 (hj:ltP A j (num M 5))
 (hcur:shapeI2997 M q b n T i W)
 (hnxt:shapeI2997 M q b n T (A.succ i) W)
 (hwork:workI M q b n T i rid E W):
 ∃old new wr mv,
  leP A old T∧leP A new T∧leP A old i∧leP A new (A.succ i)∧leP A new (A.succ old)∧
  (M).bit (headAtI M q b n T i j old) W∧(M).bit (headAtI M q b n T (A.succ i) j new) W∧
  leP A wr (num M 2)∧pairAtI M E (actionAtI M q b rid j) wr∧
  leP A mv (num M 2)∧pairAtI M E (actionAtI M q b rid (A.add (num M 6) j)) mv∧
  ((mv=A.zero∧((old=A.zero∧new=A.zero)∨old=A.succ new))∨
    (mv=oneA A∧old=new)∨(mv=num M 2∧new=A.succ old))∧
  (∀x,leP A x T→∃v,leP A v (num M 2)∧pairAtI M W (cellAtI M q b n T i j x) v∧
    pairAtI M W (cellAtI M q b n T (A.succ i) j x) (if x=old then wr else v)):=by
 classical
 have hjb:=lt_le A _ _ hj
 have hjl:ltI M j (num M 5):=(strictPA3085 A P _ _).mpr hj
 obtain ⟨old,holdT,hold,new,hnewT,hnew,wr,hwr,hw,mv,hmv,hm,hmove,hupd⟩:=hwork j hjb hjl
 have hnew':(M).bit (headAtI M q b n T (A.succ i) j new) W:=by simpa only [scEq3005 A P] using hnew
 obtain ⟨⟨p,hpi,hpT,hp⟩,hcell⟩:=hcur.2.2 j hjb hjl
 obtain ⟨⟨p',hp'i,hp'T,hp'⟩,_⟩:=hnxt.2.2 j hjb hjl
 have ho:old=p:=(hp old holdT).mp hold
 have hn:new=p':=(hp' new hnewT).mp hnew'
 have hm':pairAtI M E (actionAtI M q b rid (A.add (num M 6) j)) mv:=by
   rw [numSucc2973 A P 5,←scEq3005 A P]
   exact hm
 refine ⟨old,new,wr,mv,holdT,hnewT,ho.symm ▸ hpi,hn.symm ▸ hp'i,sourceMoveBound3503 A P old new mv hmove,
     hold,hnew',hwr,hw,hmv,hm',sourceMoveCases3503 A P old new mv hmove,?_⟩
 intro x hx
 obtain ⟨v,hv,hpair⟩:=hcell x hx
 exact ⟨v,hv,hpair,by simpa only [scEq3005 A P] using sourceCellUpdate3503 A P q b n T i j old wr W x v hupd hx hpair⟩

#print axioms sourceMoveCases3503
#print axioms sourceMoveBound3503
#print axioms sourceCellUpdate3503
#print axioms selectedWorkTrack3503
end ATG.PAResearch.ROOT3503
