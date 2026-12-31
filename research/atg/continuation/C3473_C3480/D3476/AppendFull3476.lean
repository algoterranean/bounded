import AppendMarker3476
import InitSweep3460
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
theorem appendSweep3476(q b E R n T t e W F ip p h k s:A.α)(side:Fin 3)(a v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(hs:ltP A s q)
    (ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.add t (num M 15)) T)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t (coreOrdinal3468 A P q s side.val 3 0) ip W
      (cursorHeads3468 A p h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hBlank:∀l:Nat,l≤14→V (num M 0) (A.add p (num M l))=A.zero)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t k) W):
    ∀slot:Nat,slot≤14→
      SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add t (num M slot)) (coreOrdinal3468 A P q s side.val 3 slot) ip W
        (cursorHeads3468 A (A.add p (num M slot)) h) V∧
      (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add t (num M slot)) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t j) W↔
        (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add t (num M slot)) j) W):=by
  intro slot
  induction slot with
  | zero=>
    intro _
    simp only [show num M 0=A.zero by rfl,(C).add0]
    exact ⟨hFrame,hOut,fun _ _=>trivial⟩
  | succ l ih=>
    intro hl
    obtain ⟨hf,ho,hprev⟩:=ih (by omega)
    have ht:=paidStep3460 A P t T l 15 (by omega) hPaid
    obtain ⟨hn,hnout,hbits⟩:=appendData3468 A P q b E R n T (A.add t (num M l)) e W F ip (A.add p (num M l)) h k s side l a v V ctx ht hs (by omega) ha hv hg hf hIp hInput (hBlank l (by omega)) hV hk ho
    rw [addTimeSucc3460 A P, numSucc2973 A P l,(C).addS]
    exact ⟨hn,hnout,fun j hj=>(hprev j hj).trans (hbits j hj)⟩

include P in
theorem appendFull3476(q b E R n T t e W F ip p h k s:A.α)(side:Fin 3)(a v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(hs:ltP A s q)
    (ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.add t (num M 15)) T)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t (coreOrdinal3468 A P q s side.val 3 0) ip W
      (cursorHeads3468 A p h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hBlank:∀l:Nat,l≤14→V (num M 0) (A.add p (num M l))=A.zero)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t k) W):
      SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add t (num M 15)) (coreOrdinal3468 A P q s side.val 7 0) ip W
        (cursorHeads3468 A (A.add p (num M 13)) h) (patchScratch3468 A V (A.add p (num M 14)) (num M 2))∧
      (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add t (num M 15)) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T t j) W↔
        (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add t (num M 15)) j) W):=by
  obtain ⟨hf,ho,hprev⟩:=appendSweep3476 A P q b E R n T t e W F ip p h k s side a v V ctx hs ha hv hg hPaid hFrame hIp hInput hBlank hV hk hOut 14 (by decide)
  have hpre:A.succ (A.add p (num M 13))=A.add p (num M 14):=by rw [numSucc2973 A P 13,(C).addS]
  obtain ⟨hn,hnout,hbits⟩:=appendMarker3476 A P q b E R n T (A.add t (num M 14)) e W F ip (A.add p (num M 14)) (A.add p (num M 13)) h k s side a v V ctx
    (paidStep3460 A P t T 14 15 (by decide) hPaid) hs ha hv hg hf hIp hInput hpre (hBlank 14 (by decide)) hV hk ho
  rw [addTimeSucc3460 A P t 14]
  exact ⟨hn,hnout,fun j hj=>(hprev j hj).trans (hbits j hj)⟩
#print axioms appendSweep3476
#print axioms appendFull3476
end ATG.PAResearch.D3468
