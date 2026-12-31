import GrowPath3476
import RewindSweep3476
import RewindMarker3476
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

include P in
theorem prepareTime3476(t cols:A.α):
    A.succ (A.add (A.add (A.add t (A.succ (gridEnd3452 A P cols))) (num M 15))
      (A.add (A.succ (gridEnd3452 A P cols)) (num M 13)))=
    A.add t (A.succ (A.add (gridEnd3452 A P (A.succ cols)) (gridEnd3452 A P (A.succ cols)))):=by
  rw [gridEndSucc3476 A P]
  let stop:=gridEnd3452 A P cols
  change A.succ (A.add (A.add (A.add t (A.succ stop)) (num M 15)) (A.add (A.succ stop) (num M 13)))=A.add t (A.succ (A.add (A.add stop (num M 15)) (A.add stop (num M 15))))
  simp only [numSucc2973 A P 14,numSucc2973 A P 13,(C).addS,succ_add A C,add_assoc A C]

-- Full actual setup stage of one original TM macro iteration:
-- arbitrary source column growth, rewind to origin, next beginread.
include P in
theorem actualPreparePath3476(q b E R n T t e W F ip h k s:A.α)(side:Fin 3)(a v:Nat)(V:A.α→A.α→A.α)
    (srcQ srcB srcN srcT srcI SW cols:A.α)
    (ctx:CoreCtx3452 A P q b E R n T e W F)(hs:ltP A s q)(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.succ (A.add (A.add (A.add t (A.succ (gridEnd3452 A P cols))) (num M 15)) (A.add (A.succ (gridEnd3452 A P cols)) (num M 13)))) T)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t (coreOrdinal3468 A P q s side.val 1 0) ip W
      (cursorHeads3468 A A.zero h) V)
    (hGrid:GridMatches3452 A P srcQ srcB srcN srcT srcI SW cols (V (num M 0)))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t k) W):
    let stop:=gridEnd3452 A P cols
    let time:=A.succ (A.add (A.add (A.add t (A.succ stop)) (num M 15)) (A.add (A.succ stop) (num M 13)))
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time (coreOrdinal3468 A P q s side.val 4 0) ip W
      (cursorHeads3468 A A.zero h) (appendTape3476 A P cols V)∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time j) W):=by
  dsimp
  let stop:=gridEnd3452 A P cols
  let stop':=gridEnd3452 A P (A.succ cols)
  let t1:=A.add (A.add t (A.succ stop)) (num M 15)
  let p:=A.add (A.succ stop) (num M 13)
  let U:=appendTape3476 A P cols V
  have ht:ltP A (A.add t1 p) T:=(succ_le_lt A C _ _).mp hPaid
  have ht1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ht)
  obtain ⟨f1,o1,p1⟩:=actualGrowPath3476 A P q b E R n T t e W F ip h k s side a v V srcQ srcB srcN srcT srcI SW cols ctx hs ha hv hg ht1 hFrame hGrid hIp hInput hV hk hOut
  obtain ⟨hleft,hright,hold,hblank,htail,hbinary,hquery⟩:=appendGridFields3476 A P srcQ srcB srcN srcT srcI SW cols V hGrid
  have hp:A.succ p=stop':=by
    unfold p stop'
    rw [gridEndSucc3476 A P]
    change A.succ (A.add (A.succ stop) (num M 13))=A.add stop (num M 15)
    rw [succ_add A C,numSucc2973 A P 14,numSucc2973 A P 13,(C).addS,(C).addS]
  have hb:∀x,ltP A A.zero x→leP A x p→U (num M 0) x=A.zero∨U (num M 0) x=num M 1:=by
    intro x hx hxp
    have hbound:ltP A x stop':=hp ▸ (lt_succ_le A C _ _).mpr hxp
    exact hbinary x hx hbound
  have hv':U (num M 1) h=num M v:=(hquery h).trans hV
  obtain ⟨f2,o2,p2⟩:=actualRewindSweep3476 A P q b E R n T t1 e W F ip h k s p side a v U ctx hs ha hv hg (lt_le A _ _ ht) f1 hb hIp hInput hv' hk o1 p A.zero (zero_add A C _)
  obtain ⟨f3,o3,p3⟩:=rewindMarker3476 A P q b E R n T (A.add t1 p) e W F ip h k s side a v U ctx ht hs ha hv hg f2 hIp hInput hleft hv' hk o2
  rw [scEq3005 A P] at f3 o3 p3
  exact ⟨f3,o3,fun j hj=>(p1 j hj).trans ((p2 j hj).trans (p3 j hj))⟩
#print axioms prepareTime3476
#print axioms actualPreparePath3476
end ATG.PAResearch.D3468
