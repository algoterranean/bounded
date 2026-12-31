import RightMicro3468
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem leftPreserve3476(q b E0 R n T i e W F ip h0 hprev h1 k x:A.α)(a w v:Nat)
    (c:RowVals A)(V:A.α→A.α→A.α)
    (ctx:CoreCtx3452 A P q b E0 R n T e W F)(ht:ltP A i T)
    (hx:ltP A x (coreCnt A P q))(hd:ltP A c.d (coreCnt A P q))
    (ha:a<4)(hw:w<3)(hv:v<3)
    (hc:CoreRel A P (wrapParams A P q b E0 R) x (num M w) (num M v) c)
    (hSilent:c.out=A.zero)(him:c.im=num M 1)
    (hw0:c.w0=num M w)(hw1:c.w1=num M v)(hm0:c.m0=num M 0)(hPrev:A.succ hprev=h0)(hm1:c.m1=num M 1)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (A.add (num M 67) x) ip W
      (cursorHeads3468 A h0 h1) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) h0=num M w)(hV:V (num M 1) h1=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (A.add (num M 67) c.d) ip W
      (cursorHeads3468 A (hprev) h1) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  have hn:num M 1≠A.zero:=by intro he;have h':1=0:=numInj2981 A P he;omega
  have hSc0:V (num M 0) (cursorHeads3468 A h0 h1 (num M 0))=num M w:=by
    simpa [cursorHeads3468,show num M 0=A.zero by rfl] using hW
  have hSc1:V (num M 1) (cursorHeads3468 A h0 h1 (num M 1))=num M v:=by
    simpa [cursorHeads3468,hn] using hV
  have hm:∀j,ltP A j (num M 2)→moveI M (cursorHeads3468 A h0 h1 j) (cursorHeads3468 A (hprev) h1 j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynMv,if_true,hm0]
      exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P];exact hPrev.symm)⟩
    · simp only [cursorHeads3468,dynMv,hn,if_false,hm1]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→(p=cursorHeads3468 A h0 h1 j→V j p=dynWr A c j)∧(p≠cursorHeads3468 A h0 h1 j→V j p=V j p):=by
    intro j p hj hp;refine ⟨?_,fun _=>rfl⟩
    intro he;subst p
    rcases finiteTape A P j hj with rfl|rfl
    · simpa [dynWr,hw0,cursorHeads3468] using hW
    · simpa [dynWr,hw1,cursorHeads3468,hn] using hV
  exact silentCoreStep3452 A P q b E0 R n T i e W F ip k x (num M a) (num M w) (num M v) c
    (cursorHeads3468 A h0 h1) (cursorHeads3468 A (hprev) h1) V V ctx ht hx hd
    (numeralLt A P a 4 ha) (numeralLt A P w 3 hw) (numeralLt A P v 3 hv)
    hc hSilent him hFrame hIp hInput hSc0 hSc1 hm hNew hk hOut


include P in
theorem rewindCore3476(ρ:A.Env)(s:A.α)(side:Fin 3)(w v:Nat)
    (hs:ltP A s (ρ 2))(hw:w<3)(hv:v<3)(hg:goodSide side.val v=true):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val 7 0) (num M w) (num M v)
      (phaseOut3460 A P (ρ 2) s side.val (if w=2 then 4 else 7) 0 w v (if w=2 then 1 else 0)):=by
  let x:=phaseOrdinal3444 A P (ρ 2) s side.val 7 0
  let c:=phaseOut3460 A P (ρ 2) s side.val (if w=2 then 4 else 7) 0 w v (if w=2 then 1 else 0)
  apply coreCase3444 A P ρ x w v c (.old side 7 0 s) A.zero hw hv
  · exact oldOrdinalExact3444 A P (ρ 2) s side 7 0 ⟨by decide,hs⟩
  · trivial
  · have h:oldDispatch3364 side.val 7 0 w v=if w=2 then outD3364 (st side.val 4 121 0) w v 1 1 else outD3364 (st side.val 7 121 0) w v 0 1:=by
      by_cases he:w=2 <;> simp [oldDispatch3364,hg,he,Id.run,pure,Bind.bind]
    change feval E (openEnv3380 A (coreEnv3444 A P ρ x w v c) s A.zero) (oldDispatch3364 side.val 7 0 w v)
    rw [h]
    by_cases he:w=2
    · rw [if_pos he];simpa only [c,if_pos he] using phaseOutExact3460 A P ρ (ρ 2) s x side.val 4 0 w v w 1 rfl
    · rw [if_neg he];simpa only [c,if_neg he] using phaseOutExact3460 A P ρ (ρ 2) s x side.val 7 0 w v w 0 rfl

include P in
theorem rewindData3476(q b E0 R n T i e W F ip p hp h k s:A.α)(side:Fin 3)(a w v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E0 R n T e W F)(ht:ltP A i T)(hs:ltP A s q)
    (ha:a<4)(hw:w<2)(hv:v<3)(hg:goodSide side.val v=true)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (coreOrdinal3468 A P q s side.val 7 0) ip W (cursorHeads3468 A p h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hPrev:A.succ hp=p)(hW:V (num M 0) p=num M w)(hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (coreOrdinal3468 A P q s side.val 7 0) ip W
      (cursorHeads3468 A hp h) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  let c:=phaseOut3460 A P q s side.val 7 0 w v 0
  have hc:=rewindCore3476 A P (wrapParams A P q b E0 R) s side w v hs (by omega) hv hg
  simp only [if_neg (show w≠2 by omega)] at hc
  exact leftPreserve3476 A P q b E0 R n T i e W F ip p hp h k
    (phaseOrdinal3444 A P q s side.val 7 0) a w v c V ctx ht
    (phaseLive3468 A P q s side 7 0 ⟨by decide,hs⟩) (phaseLive3468 A P q s side 7 0 ⟨by decide,hs⟩)
    ha (by omega) hv hc rfl rfl rfl rfl rfl hPrev rfl hFrame hIp hInput hW hV hk hOut
#print axioms leftPreserve3476
#print axioms rewindCore3476
#print axioms rewindData3476
end ATG.PAResearch.D3468
