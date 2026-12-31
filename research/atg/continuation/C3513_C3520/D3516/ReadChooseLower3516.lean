import FiveReadLower3516
import ReadChoose3492
namespace ATG.PAResearch.D3516
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484
open ATG.PAResearch.D3492
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 9000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem actualReadChooseLower3516(t srcN srcT srcI SW SF hsrc cols:A.α)(V:A.α→A.α→A.α)
    (hV:D.V=appendTape3476 A P cols V)
    (hg:GridMatches3452 A P D.q D.b srcN srcT srcI SW cols (V (num M 0)))
    (hshape:shapeI2997 M D.q D.b srcN srcT srcI SW)(hstep:stepI M D.q D.b srcN srcT srcI D.E SW SF)
    (hi:ltP A srcI cols)(hcut:∀p,ltP A p cols→leP A p srcT)
    (hsb:(M).bit (stateAtI M D.q D.b srcN srcT srcI D.s) SW)
    (hh:leP A hsrc (sc M srcN))(hhb:(M).bit (inputAtI M D.q D.b srcN srcT srcI hsrc) SW)
    (ha:inputSymbolI M srcN hsrc (num M (virtual D.side.val D.v)) SF)
    (hPaid:leP A (A.succ (A.add t (A.mul (readBudget3492 A P cols) (num M 5)))) D.T)
    (hf:scanFrame3484 A P D t 4 0 A.zero):
    ∃(time:A.α)(w:Nat→Nat),
      leP A t time∧leP A time (A.add t (A.mul (readBudget3492 A P cols) (num M 5)))∧
      (∀j,j<5→w j<3)∧(∀j,j<5→ readI M D.q D.b srcN srcT srcI (num M j) (num M (w j)) SW)∧
      let rid:=scanRowI M D.s (num M (virtual D.side.val D.v)) (num M (w 0)) (num M (w 1)) (num M (w 2)) (num M (w 3)) (num M (w 4))
      ltP A rid (A.mul (num M 972) D.q)∧
      nextStateI M D.q D.b srcN srcT srcI rid D.E SW ∧ nextInputI M D.q D.b srcN srcT srcI rid hsrc D.E SW ∧ workI M D.q D.b srcN srcT srcI rid D.E SW∧
      SFrame A P (scanQ3484 A P D) (scanB3484 A P D) D.n D.T (sc M time)
        (coreOrdinal3468 A P D.q rid D.side.val 14 0) D.ip D.W
          (cursorHeads3468 A A.zero D.h) D.V∧
      (M).bit (sOutLen M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T (sc M time) D.k) D.W∧
      ∀j,ltP A j D.k→((M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T D.base j) D.W↔
        (M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T (sc M time) j) D.W):=by
  obtain ⟨w,hw,hreads⟩:=sourceReadTuple3492 A P D.q D.b srcN srcT srcI SW cols V hg hshape hi hcut
  have hcap:= (succ_le_lt A C _ _).mp hPaid
  obtain ⟨time,hMin,ht,hr⟩:=actualReadFiveLower3516 A P D t D.q D.b srcN srcT srcI SW cols V w hw hreads hV hg hshape hi hcut (lt_le A _ _ hcap) hf
  have ht':ltP A time D.T:=le_lt_trans A C _ _ _ ht hcap
  have hLeft:D.V (num M 0) A.zero=num M 2:=by rw [hV];exact (appendGridFields3476 A P D.q D.b srcN srcT srcI SW cols V hg).1
  obtain ⟨hbound,hfr,hout,hbits⟩:=actualChooseStep3492 A P D time (w 0) (w 1) (w 2) (w 3) (w 4)
    (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) (hw 3 (by decide)) (hw 4 (by decide)) ht' hr hLeft
  obtain ⟨hn,hm,hwork⟩:=selectedOriginal3452 A P D.q D.b srcN srcT srcI SW D.E SF D.s hsrc _
    (num M (w 0)) (num M (w 1)) (num M (w 2)) (num M (w 3)) (num M (w 4))
    hshape hstep D.hs hsb hh hhb ha (hreads 0 (by decide)) (hreads 1 (by decide)) (hreads 2 (by decide)) (hreads 3 (by decide)) (hreads 4 (by decide))
  exact ⟨time,w,hMin,ht,hw,hreads,hbound,hn,hm,hwork,hfr,hout,hbits⟩
#print axioms actualReadChooseLower3516
end ATG.PAResearch.D3516
