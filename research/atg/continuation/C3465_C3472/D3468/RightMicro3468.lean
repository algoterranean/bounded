import FrozenBridge3468
import AppendRows3460
import VirtualPA3444
import CoreSilent3452
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
noncomputable def coreOrdinal3468(q s:A.α)(side phase slot:Nat):A.α:=
  A.add (num M 67) (phaseOrdinal3444 A P q s side phase slot)

-- A genuine silent source-core physical right microstep with unchanged
-- writes and query head. The exact row must be given from actual literal
-- dispatcher. No assumed transition, no external iteration.
include P in
theorem rightPreserve3468(q b E R n T i e W F ip h0 h1 k x:A.α)(a w v:Nat)
    (c:RowVals A)(V:A.α→A.α→A.α)
    (ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)
    (hx:ltP A x (coreCnt A P q))(hd:ltP A c.d (coreCnt A P q))
    (ha:a<4)(hw:w<3)(hv:v<3)
    (hc:CoreRel A P (wrapParams A P q b E R) x (num M w) (num M v) c)
    (hSilent:c.out=A.zero)(him:c.im=num M 1)
    (hw0:c.w0=num M w)(hw1:c.w1=num M v)(hm0:c.m0=num M 2)(hm1:c.m1=num M 1)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (A.add (num M 67) x) ip W
      (cursorHeads3468 A h0 h1) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) h0=num M w)(hV:V (num M 1) h1=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (A.add (num M 67) c.d) ip W
      (cursorHeads3468 A (A.succ h0) h1) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  have hn:num M 1≠A.zero:=by intro he;have h':1=0:=numInj2981 A P he;omega
  have hSc0:V (num M 0) (cursorHeads3468 A h0 h1 (num M 0))=num M w:=by
    simpa [cursorHeads3468,show num M 0=A.zero by rfl] using hW
  have hSc1:V (num M 1) (cursorHeads3468 A h0 h1 (num M 1))=num M v:=by
    simpa [cursorHeads3468,hn] using hV
  have hm:∀j,ltP A j (num M 2)→moveI M (cursorHeads3468 A h0 h1 j) (cursorHeads3468 A (A.succ h0) h1 j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynMv,if_true,hm0]
      exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
    · simp only [cursorHeads3468,dynMv,hn,if_false,hm1]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→(p=cursorHeads3468 A h0 h1 j→V j p=dynWr A c j)∧(p≠cursorHeads3468 A h0 h1 j→V j p=V j p):=by
    intro j p hj hp;refine ⟨?_,fun _=>rfl⟩
    intro he;subst p
    rcases finiteTape A P j hj with rfl|rfl
    · simpa [dynWr,hw0,cursorHeads3468] using hW
    · simpa [dynWr,hw1,cursorHeads3468,hn] using hV
  exact silentCoreStep3452 A P q b E R n T i e W F ip k x (num M a) (num M w) (num M v) c
    (cursorHeads3468 A h0 h1) (cursorHeads3468 A (A.succ h0) h1) V V ctx ht hx hd
    (numeralLt A P a 4 ha) (numeralLt A P w 3 hw) (numeralLt A P v 3 hv)
    hc hSilent him hFrame hIp hInput hSc0 hSc1 hm hNew hk hOut

include P in
theorem phaseLive3468(q s:A.α)(side:Fin 3)(phase:Fin 27)(slot:Nat)
    (h:validShape3380 A P q (.old side phase slot s)):
    ltP A (phaseOrdinal3444 A P q s side.val phase.val slot) (coreCnt A P q):=
  shapeAddressBound A P q _ _ (oldOrdinalExact3444 A P q s side phase slot h)

-- Physical source boundary→right scan. Query virtual input side stays
-- fixed; work0 sentinel is a real scratch cell and is rewritten identically.
include P in
theorem boundaryAdvance3468(q b E R n T i e W F ip h k s:A.α)(side:Fin 3)(a v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)(hs:ltP A s q)
    (ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (coreOrdinal3468 A P q s side.val 1 0) ip W (cursorHeads3468 A A.zero h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) A.zero=num M 2)(hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (coreOrdinal3468 A P q s side.val 2 0) ip W
      (cursorHeads3468 A (A.succ A.zero) h) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  let c:=phaseOut3460 A P q s side.val 2 0 2 v 2
  exact rightPreserve3468 A P q b E R n T i e W F ip A.zero h k
    (phaseOrdinal3444 A P q s side.val 1 0) a 2 v c V ctx ht
    (phaseLive3468 A P q s side 1 0 ⟨by decide,hs⟩) (phaseLive3468 A P q s side 2 0 ⟨by decide,hs⟩)
    ha (by decide) hv (boundaryCore3460 A P (wrapParams A P q b E R) s side v hs hv hg)
    rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut

include P in
theorem rightDataAdvance3468(q b E R n T i e W F ip h0 h k s:A.α)(side:Fin 3)(a w v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)(hs:ltP A s q)
    (ha:a<4)(hw:w<2)(hv:v<3)(hg:goodSide side.val v=true)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (coreOrdinal3468 A P q s side.val 2 0) ip W (cursorHeads3468 A h0 h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) h0=num M w)(hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (coreOrdinal3468 A P q s side.val 2 0) ip W
      (cursorHeads3468 A (A.succ h0) h) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  let c:=phaseOut3460 A P q s side.val 2 0 w v 2
  have hc:=rightCore3460 A P (wrapParams A P q b E R) s side w v hs (by omega) hv hg
  have hh:w≠2:=by omega
  simp only [if_neg hh] at hc
  exact rightPreserve3468 A P q b E R n T i e W F ip h0 h k
    (phaseOrdinal3444 A P q s side.val 2 0) a w v c V ctx ht
    (phaseLive3468 A P q s side 2 0 ⟨by decide,hs⟩) (phaseLive3468 A P q s side 2 0 ⟨by decide,hs⟩)
    ha (by omega) hv hc rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut

#print axioms rightPreserve3468
#print axioms phaseLive3468
#print axioms boundaryAdvance3468
#print axioms rightDataAdvance3468
end ATG.PAResearch.D3468
