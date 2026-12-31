import PhaseStep3484
import InitSweep3460
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Fixed actual history and data for a read-only sequence of source
-- core phases. Every frame names the same represented W_e.
structure ScanData3484 where
  q : A.α
  b : A.α
  E : A.α
  R : A.α
  n : A.α
  T : A.α
  e : A.α
  W : A.α
  F : A.α
  ip : A.α
  h : A.α
  k : A.α
  s : A.α
  base : A.α
  side : Fin 3
  a : Nat
  v : Nat
  V : A.α→A.α→A.α
  ctx : CoreCtx3452 A P q b E R n T e W F
  hs : ltP A s q
  ha : a<4
  hv : v<3
  hg : goodSide side.val v=true
  hIp : leP A ip (sc M n)
  hInput : inputSymbolI M n ip (num M a) F
  hV : V (num M 1) h=num M v
  hk : leP A k T
variable(D:ScanData3484 A P)
noncomputable def scanQ3484:A.α:=wrapQ A P D.q
noncomputable def scanB3484:A.α:=(M).length (A.succ (scanQ3484 A P D))
def scanFrame3484(i:A.α)(phase:Fin 27)(slot:Nat)(p:A.α):Prop:=
  SFrame A P (scanQ3484 A P D) (scanB3484 A P D) D.n D.T i (coreOrdinal3468 A P D.q D.s D.side.val phase.val slot) D.ip D.W
    (cursorHeads3468 A p D.h) D.V∧
  (M).bit (sOutLen M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T i D.k) D.W∧
  ∀j,ltP A j D.k→((M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T D.base j) D.W↔
    (M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T i j) D.W)

include P in
theorem scanAdvance3484(i p p':A.α)(phase next:Fin 27)(slot slot' w mv:Nat)
    (ht:ltP A i D.T)
    (hs:validShape3380 A P D.q (.old D.side phase slot D.s))
    (hs':validShape3380 A P D.q (.old D.side next slot' D.s))
    (hf:phase.val≠26)(hw:w<3)
    (hDisp:oldDispatch3364 D.side.val phase.val slot w D.v=
      outD3364 (st D.side.val next.val (slotRad3364 next.val) slot') w D.v mv 1)
    (hMove:(mv=0∧A.succ p'=p)∨(mv=1∧p'=p)∨(mv=2∧p'=A.succ p))
    (hFrame:scanFrame3484 A P D i phase slot p)(hW:D.V (num M 0) p=num M w):
    scanFrame3484 A P D (sc M i) next slot' p':=by
  have hc:=phaseCore3484 A P (wrapParams A P D.q D.b D.E D.R) D.s D.side phase next slot slot' w D.v mv hs hf hw D.hv hDisp
  obtain ⟨hn,ho,hbits⟩:=phaseAdvance3484 A P D.q D.b D.E D.R D.n D.T i D.e D.W D.F D.ip p p' D.h D.k D.s D.side phase next slot slot' D.a w D.v mv D.V D.ctx ht hs hs' D.ha hw D.hv hc hMove hFrame.1 D.hIp D.hInput hW D.hV D.hk hFrame.2.1
  exact ⟨hn,ho,fun j hj=>(hFrame.2.2 j hj).trans (hbits j hj)⟩

-- Reuse real native shape to obtain a legal scanned trit from arbitrary
-- internal p. On read-only phases we need no separate external value
-- assumption about interior positions for finite slot moves.
include P in
theorem scanLegal3484(i p:A.α)(phase:Fin 27)(slot:Nat)
    (hFrame:scanFrame3484 A P D i phase slot p)(hLegal:∀x,leP A x D.T→∃w:Nat,w<3∧D.V (num M 0) x=num M w):
    ∃w:Nat,w<3∧D.V (num M 0) p=num M w:=by
  have h0:ltP A A.zero (num M 2):=numeralLt A P 0 2 (by decide)
  have hp:leP A p D.T:=by
    simpa [cursorHeads3468] using (hFrame.1.2.2 A.zero h0).1
  exact hLegal p hp
#print axioms scanAdvance3484
#print axioms scanLegal3484
end ATG.PAResearch.D3484
