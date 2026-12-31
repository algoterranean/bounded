import RightSweep3468
import RightMarker3468
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3377 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3452 ATG.PAResearch.D3460
open ATG.TwoSorted
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Entire arbitrary internal boundary/right scan/delimiter wipe:
-- exact elapsed t + (1+15*cols) + 1, no query movement and no old
-- output changes. The actual appended marker phase starts at oldEnd+1.
include P in
theorem actualRightPath3468(q b E R n T t e W F ip h k s:A.α)(side:Fin 3)(a v:Nat)(V:A.α→A.α→A.α)
    (srcQ srcB srcN srcT srcI SW cols:A.α)
    (ctx:CoreCtx3452 A P q b E R n T e W F)(hs:ltP A s q)(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.add t (A.succ (gridEnd3452 A P cols))) T)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t (coreOrdinal3468 A P q s side.val 1 0) ip W
      (cursorHeads3468 A A.zero h) V)
    (hGrid:GridMatches3452 A P srcQ srcB srcN srcT srcI SW cols (V (num M 0)))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t k) W):
    let stop:=gridEnd3452 A P cols
    let time:=A.add t (A.succ stop)
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time (coreOrdinal3468 A P q s side.val 3 0) ip W
      (cursorHeads3468 A (A.succ stop) h) (patchScratch3468 A V stop A.zero)∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time j) W):=by
  dsimp
  let stop:=gridEnd3452 A P cols
  let z:=A.mul (num M 15) cols
  have he:stop=A.succ z:=rfl
  have ht:ltP A t T:=by
    have hpos:ltP A A.zero (A.succ stop):=succ_pos A C _
    have hlt:=add_lt_mono_left A C _ _ t hpos
    rw [(C).add0] at hlt
    exact lt_le_trans A C _ _ _ hlt hPaid
  obtain ⟨f1,o1,p1⟩:=boundaryAdvance3468 A P q b E R n T t e W F ip h k s side a v V ctx ht hs ha hv hg hFrame hIp hInput hGrid.1 hV hk hOut
  let start:=sc M t
  have hbudget:leP A (A.add start stop) T:=by
    change leP A (A.add (sc M t) stop) T
    rw [scEq3005 A P,succ_add A C,←(C).addS]
    exact hPaid
  have hz:ltP A z stop:=he.symm ▸ lt_self_succ A C z
  obtain ⟨f2,o2,p2⟩:=actualRightSweep3468 A P q b E R n T t start e W F ip h k s side a v
    (cursorHeads3468 A A.zero h) V srcQ srcB srcN srcT srcI SW cols (coreOrdinal3468 A P q s side.val 1 0) ip
    ctx hs ha hv hg hbudget hFrame hGrid f1 hIp hInput hV hk o1 z hz
  have ht':ltP A (A.add start z) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hz) hbudget
  rw [←he] at f2
  obtain ⟨f3,o3,p3⟩:=rightMarkerAdvance3468 A P q b E R n T (A.add start z) e W F ip stop h k s side a v V ctx ht' hs ha hv hg
    f2 hIp hInput hGrid.2.1 hV hk o2
  have htime:sc M (A.add start z)=A.add t (A.succ stop):=by
    unfold start
    rw [scEq3005 A P,scEq3005 A P,succ_add A C,he,(C).addS,(C).addS]
  rw [htime] at f3 o3 p3
  exact ⟨f3,o3,fun j hj=>(p1 j hj).trans ((p2 j hj).trans (p3 j hj))⟩
#print axioms actualRightPath3468
end ATG.PAResearch.D3468
