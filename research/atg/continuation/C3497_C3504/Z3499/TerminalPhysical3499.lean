import TerminalRoute3499
import SourceHorizon3491
namespace ATG.PAResearch.Z3499
open ATG.PAResearch.Z3491 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3444
open ATG.PAResearch.D3436 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual phase26 no-move (including clamped left/right input motion)
-- directly enters signed clear_find, moving the scratch head to 1.
include P in
theorem terminalDirect3499(q b E R n T i e W F ip h k r:A.α)(side:Fin 3)(sg:Fin 2)(a mv v:Nat)
 (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)
 (hr:ltP A r (A.mul (num M 972) q))(ha:a<4)(hv:v<3)(hm:mv<3)(hg:goodSide side.val v=true)
 (hstay:moving3499 side.val mv=false)
 (hd:destRel3229 A P q b E R r (termDest3499 A q sg.val))
 (hact:pairAtI M E (actionAtI M q b r (num M 5)) (num M mv))
 (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
   (coreOrdinal3468 A P q r side.val 26 0) ip W (cursorHeads3468 A A.zero h) V)
 (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
 (hW:V (num M 0) A.zero=num M 2)(hV:V (num M 1) h=num M v)
 (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
 SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i)
   (A.add (num M 67) (clearFindOrd3499 A P q side.val sg.val)) ip W (cursorHeads3468 A (A.succ A.zero) h) V∧
 (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
 ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
   (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
 let x:=phaseOrdinal3444 A P q r side.val 26 0
 let c:RowVals A:=⟨clearFindOrd3499 A P q side.val sg.val,num M 2,num M v,num M 1,num M 2,num M 1,A.zero⟩
 have hc:=terminalFinishCore3499 A P (wrapParams A P q b E R) r side sg mv v hr hv hm hg hd hact
 simp [finishRow3499,hstay] at hc
 exact rightPreserve3468 A P q b E R n T i e W F ip A.zero h k x a 2 v c V ctx ht
   (phaseLive3468 A P q r side 26 0 ⟨by decide,hr⟩) (clearFindBound3499 A P q side sg)
   ha (by decide) hv hc rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut

-- Moving finish phase enters actual arrival ordinal, preserving all
-- cells and scratch head at 0; the only physical change is query head.
include P in
theorem terminalMoving3499(q b E R n T i e W F ip h h' k r:A.α)(side:Fin 3)(sg m:Fin 2)(a v:Nat)
 (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)
 (hr:ltP A r (A.mul (num M 972) q))(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
 (hmoving:moving3499 side.val (2*m.val)=true)
 (hd:destRel3229 A P q b E R r (termDest3499 A q sg.val))
 (hact:pairAtI M E (actionAtI M q b r (num M 5)) (num M (2*m.val)))
 (hmove:moveI M h h' (num M (2*m.val)))
 (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
   (coreOrdinal3468 A P q r side.val 26 0) ip W (cursorHeads3468 A A.zero h) V)
 (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
 (hW:V (num M 0) A.zero=num M 2)(hV:V (num M 1) h=num M v)
 (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
 SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i)
   (A.add (num M 67) (arriveOrd3499 A P q (termDest3499 A q sg.val) (2*m.val))) ip W
   (cursorHeads3468 A A.zero h') V∧
 (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
 ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
   (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
 let x:=phaseOrdinal3444 A P q r side.val 26 0
 let c:RowVals A:=⟨arriveOrd3499 A P q (termDest3499 A q sg.val) (2*m.val),num M 2,num M v,num M 1,num M 1,num M (2*m.val),A.zero⟩
 let H:=cursorHeads3468 A A.zero h
 let H':=cursorHeads3468 A A.zero h'
 have hm:(2*m.val)<3:=by have hh:=m.isLt;omega
 have hc:=terminalFinishCore3499 A P (wrapParams A P q b E R) r side sg (2*m.val) v hr hv hm hg hd hact
 simp [finishRow3499,hmoving] at hc
 have hne:num M 1≠A.zero:=by intro he;have hh:=numInj2981 A P (show num M 1=num M 0 from he);omega
 have hh:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A c j):=by
   intro j hj
   rcases finiteTape A P j hj with rfl|rfl
   · simp only [H,H',cursorHeads3468,dynMv,if_true,c]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   · simp only [H,H',cursorHeads3468,dynMv,hne,if_false,c]
     exact hmove
 have hnew:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V j p=dynWr A c j)∧(p≠H j→V j p=V j p):=by
   intro j p hj hp
   refine ⟨?_,fun _=>rfl⟩
   intro he;subst p
   rcases finiteTape A P j hj with rfl|rfl
   · simpa only [H,cursorHeads3468,dynWr,if_true,c] using hW
   · simpa only [H,cursorHeads3468,dynWr,hne,if_false,c] using hV
 exact silentCoreStep3452 A P q b E R n T i e W F ip k x (num M a) (num M 2) (num M v) c H H' V V ctx ht
   (phaseLive3468 A P q r side 26 0 ⟨by decide,hr⟩)
   (shapeAddressBound A P q _ _ (arriveShape3499 A P q m sg))
   (numeralLt A P a 4 ha) (numeralLt A P 2 3 (by decide)) (numeralLt A P v 3 hv) hc rfl rfl hFrame hIp hInput
   (by simpa [H,cursorHeads3468,show num M 0=A.zero from rfl] using hW)
   (by simpa [H,cursorHeads3468,hne] using hV) hh hnew hk hOut

-- Arrival after the true input movement: literal new query trit chooses
-- side, sign remains exactly the original decoded terminal sign.
include P in
theorem terminalArrival3499(q b E R n T i e W F ip h k:A.α)(m sg:Fin 2)(a v:Nat)
 (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)
 (ha:a<4)(hv:v<3)
 (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
   (A.add (num M 67) (arriveOrd3499 A P q (termDest3499 A q sg.val) (2*m.val))) ip W
   (cursorHeads3468 A A.zero h) V)
 (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
 (hW:V (num M 0) A.zero=num M 2)(hV:V (num M 1) h=num M v)
 (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
 SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i)
   (A.add (num M 67) (clearFindOrd3499 A P q (arrivalSide3499 (2*m.val) v) sg.val)) ip W
   (cursorHeads3468 A (A.succ A.zero) h) V∧
 (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
 ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
   (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
 let x:=arriveOrd3499 A P q (termDest3499 A q sg.val) (2*m.val)
 let c:=arrivalRow3499 A P q m.val sg.val v
 have hSide:arrivalSide3499 (2*m.val) v<3:=by unfold arrivalSide3499;split <;> (try split) <;> omega
 exact rightPreserve3468 A P q b E R n T i e W F ip A.zero h k x a 2 v c V ctx ht
   (shapeAddressBound A P q _ _ (arriveShape3499 A P q m sg))
   (clearFindBound3499 A P q ⟨_,hSide⟩ sg)
   ha (by decide) hv (terminalArrivalCore3499 A P (wrapParams A P q b E R) m sg v hv)
   rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut

#print axioms terminalDirect3499
#print axioms terminalMoving3499
#print axioms terminalArrival3499
end ATG.PAResearch.Z3499
