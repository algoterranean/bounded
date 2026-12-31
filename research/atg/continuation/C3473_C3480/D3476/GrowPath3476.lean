import AppendGrid3476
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

-- Entire actual arbitrary-width grid growth: left boundary to the
-- new marker, then one physical step left. Exact paid elapsed time.
include P in
theorem actualGrowPath3476(q b E R n T t e W F ip h k s:A.α)(side:Fin 3)(a v:Nat)(V:A.α→A.α→A.α)
    (srcQ srcB srcN srcT srcI SW cols:A.α)
    (ctx:CoreCtx3452 A P q b E R n T e W F)(hs:ltP A s q)(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.add (A.add t (A.succ (gridEnd3452 A P cols))) (num M 15)) T)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t (coreOrdinal3468 A P q s side.val 1 0) ip W
      (cursorHeads3468 A A.zero h) V)
    (hGrid:GridMatches3452 A P srcQ srcB srcN srcT srcI SW cols (V (num M 0)))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t k) W):
    let stop:=gridEnd3452 A P cols
    let time:=A.add (A.add t (A.succ stop)) (num M 15)
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time (coreOrdinal3468 A P q s side.val 7 0) ip W
      (cursorHeads3468 A (A.add (A.succ stop) (num M 13)) h) (appendTape3476 A P cols V)∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T time j) W):=by
  dsimp
  let stop:=gridEnd3452 A P cols
  let t1:=A.add t (A.succ stop)
  have hPaid1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A t1 (num M 15)) hPaid
  obtain ⟨f1,o1,p1⟩:=actualRightPath3468 A P q b E R n T t e W F ip h k s side a v V srcQ srcB srcN srcT srcI SW cols ctx hs ha hv hg hPaid1 hFrame hGrid hIp hInput hV hk hOut
  let U:=patchScratch3468 A V stop A.zero
  have hBlank:∀l:Nat,l≤14→U (num M 0) (A.add (A.succ stop) (num M l))=A.zero:=by
    intro l hl
    have hlt:ltP A stop (A.add (A.succ stop) (num M l)):=lt_le_trans A C _ _ _ (lt_self_succ A C stop) (add_ge_left A _ _)
    have hn:A.add (A.succ stop) (num M l)≠stop:=by intro he;rw [he] at hlt;exact lt_irrefl A C _ hlt
    simp [U,patchScratch3468,show num M 0=A.zero by rfl,hn];exact hGrid.2.2.2 _ hlt
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hV':U (num M 1) h=num M v:=by simpa [U,patchScratch3468,hn] using hV
  obtain ⟨f2,o2,p2⟩:=appendFull3476 A P q b E R n T t1 e W F ip (A.succ stop) h k s side a v U ctx hs ha hv hg hPaid f1 hIp hInput hBlank hV' hk o1
  have hEnd:A.add (A.succ stop) (num M 14)=gridEnd3452 A P (A.succ cols):=by
    rw [gridEndSucc3476 A P,succ_add A C,numSucc2973 A P 14,(C).addS]
  rw [hEnd] at f2
  exact ⟨f2,o2,fun j hj=>(p1 j hj).trans (p2 j hj)⟩
#print axioms actualGrowPath3476
end ATG.PAResearch.D3468
