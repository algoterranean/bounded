import WriteBoth3492
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Write-side context retains actual source row provenance, which is
-- bounded by 972*q, not by q as the read-side state parameter is.
structure WriteData3500 where
  D:ScanData3484 A P
  rid:A.α
  V:A.α→A.α→A.α
  hrid:ltP A rid (A.mul (num M 972) D.q)
  hV:V (num M 1) D.h=num M D.v
variable(WD:WriteData3500 A P)
def wf3500(time:A.α)(phase:Fin 27)(slot:Nat)(p:A.α):Prop:=
  writeFrame3492 A P WD.D WD.rid time phase slot p WD.V

-- Actual unchanged-cell write-side phase transition. State provenance
-- remains the exact historical source row chosen by the read tuple.
include P in
theorem wAdvance3500(i p p':A.α)(phase next:Fin 27)(slot slot' w mv:Nat)
    (ht:ltP A i WD.D.T)
    (hs:validShape3380 A P WD.D.q (.old WD.D.side phase slot WD.rid))
    (hs':validShape3380 A P WD.D.q (.old WD.D.side next slot' WD.rid))
    (hf:phase.val≠26)(hw:w<3)
    (hDisp:oldDispatch3364 WD.D.side.val phase.val slot w WD.D.v=
      outD3364 (st WD.D.side.val next.val (slotRad3364 next.val) slot') w WD.D.v mv 1)
    (hMove:(mv=0∧A.succ p'=p)∨(mv=1∧p'=p)∨(mv=2∧p'=A.succ p))
    (hFrame:wf3500 A P WD i phase slot p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) next slot' p':=by
  let D:=WD.D
  have hc:=phaseCore3484 A P (wrapParams A P D.q D.b D.E D.R) WD.rid D.side phase next slot slot' w D.v mv hs hf hw D.hv hDisp
  obtain ⟨hn,ho,hbits⟩:=phaseAdvance3484 A P D.q D.b D.E D.R D.n D.T i D.e D.W D.F D.ip p p' D.h D.k WD.rid D.side phase next slot slot' D.a w D.v mv WD.V D.ctx ht hs hs' D.ha hw D.hv hc hMove hFrame.1 D.hIp D.hInput hW WD.hV D.hk hFrame.2.1
  exact ⟨hn,ho,fun j hj=>(hFrame.2.2 j hj).trans (hbits j hj)⟩
include P in
theorem wLegal3500(i p:A.α)(phase:Fin 27)(slot:Nat)
    (hf:wf3500 A P WD i phase slot p)(hLegal:∀x,leP A x WD.D.T→∃w:Nat,w<3∧WD.V (num M 0) x=num M w):
    ∃w:Nat,w<3∧WD.V (num M 0) p=num M w:=by
  have h0:ltP A A.zero (num M 2):=numeralLt A P 0 2 (by decide)
  have hp:leP A p WD.D.T:=by simpa [cursorHeads3468] using (hf.1.2.2 A.zero h0).1
  exact hLegal p hp
#print axioms wAdvance3500
#print axioms wLegal3500
end ATG.PAResearch.D3500
