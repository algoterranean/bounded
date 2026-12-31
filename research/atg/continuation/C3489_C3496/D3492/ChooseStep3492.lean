import ScanFrame3484
import ChoosePhysical3444
import ChooseBound3385
namespace ATG.PAResearch.D3492
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (teval)
open scoped Classical
set_option maxHeartbeats 9000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C

include P in
theorem actualChooseDest3492(r:Nat)(hr:r<243):
    ltP A (A.add (A.mul (num M 972) D.s) (num M (243*virtual D.side.val D.v+r))) (A.mul (num M 972) D.q):=by
  let ρ:A.Env:=fun j=>if j=7 then D.s else D.q
  have hh:=chooseRidBound A P ρ D.side.val r D.v D.side.isLt hr D.hv D.hg (by simpa [ρ] using D.hs)
  simpa [ρ,scale3364,pT,Arithmetic.teval,coeffTExact3356 A P] using hh

-- Actual phase5 chooses the historical source row identified by tuple
-- of five trits and actual virtual input symbol. It selects precisely
-- phase14 slot0 with internal original row provenance, not an abstract
-- next-state relation or surrogate output checker.
include P in
theorem actualChooseStep3492(t:A.α)(w0 w1 w2 w3 w4:Nat)
    (h0:w0<3)(h1:w1<3)(h2:w2<3)(h3:w3<3)(h4:w4<3)
    (hPaid:ltP A t D.T)(hf:scanFrame3484 A P D t 5 (accFive3444 w0 w1 w2 w3 w4) A.zero)
    (hLeft:D.V (num M 0) A.zero=num M 2):
    let rid:=scanRowI M D.s (num M (virtual D.side.val D.v)) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
    ltP A rid (A.mul (num M 972) D.q)∧
    SFrame A P (scanQ3484 A P D) (scanB3484 A P D) D.n D.T (sc M t)
      (coreOrdinal3468 A P D.q rid D.side.val 14 0) D.ip D.W
        (cursorHeads3468 A A.zero D.h) D.V∧
    (M).bit (sOutLen M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T (sc M t) D.k) D.W∧
    ∀j,ltP A j D.k→((M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T D.base j) D.W↔
      (M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T (sc M t) j) D.W):=by
  dsimp
  let r:=accFive3444 w0 w1 w2 w3 w4
  let rid:=scanRowI M D.s (num M (virtual D.side.val D.v)) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
  have hr:r<243:=by unfold r accFive3444;omega
  have hrid:ltP A rid (A.mul (num M 972) D.q):=by
    unfold rid
    rw [scanFiveExact3444 A P]
    exact actualChooseDest3492 A P D r hr
  let c:RowVals A:=⟨phaseOrdinal3444 A P D.q rid D.side.val 14 0,num M 2,num M D.v,num M 1,num M 1,num M 1,A.zero⟩
  have hc:=chooseFiveRow3444 A P (wrapParams A P D.q D.b D.E D.R) D.s D.side 2 D.v w0 w1 w2 w3 w4 D.hs (by decide) D.hv D.hg h0 h1 h2 h3 h4
  have hx:=phaseLive3468 A P D.q D.s D.side 5 r ⟨hr,D.hs⟩
  have hd:=phaseLive3468 A P D.q rid D.side 14 0 ⟨by decide,hrid⟩
  obtain ⟨hn,ho,hbits⟩:=stayPreserve3476 A P D.q D.b D.E D.R D.n D.T t D.e D.W D.F D.ip A.zero D.h D.k
    (phaseOrdinal3444 A P D.q D.s D.side.val 5 r) D.a 2 D.v c D.V D.ctx hPaid hx hd D.ha (by decide) D.hv hc rfl rfl rfl rfl rfl rfl hf.1 D.hIp D.hInput hLeft D.hV D.hk hf.2.1
  exact ⟨hrid,hn,ho,fun j hj=>(hf.2.2 j hj).trans (hbits j hj)⟩
#print axioms actualChooseDest3492
#print axioms actualChooseStep3492
end ATG.PAResearch.D3492
