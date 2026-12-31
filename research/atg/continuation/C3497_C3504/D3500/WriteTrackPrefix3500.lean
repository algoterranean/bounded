import WriteSeek3500
import WritePatch3500
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual write-side marker seek through arbitrary source columns,
-- then exact selected high and low physical writes. End at the old
-- marker ready for genuine source head-motion action.
include P in
theorem actualWritePrefix3500(t col:A.α)(r w0 w1 z:Nat)(hr:r<5)(hw0:w0<3)(hw1:w1<3)(hz:z<3)
    (hPaid:leP A (A.add (A.add (A.add t (num M (3*r+4))) (A.mul (num M 16) col)) (num M 4)) WD.D.T)
    (hLegal:∀x,leP A x WD.D.T→∃w:Nat,w<3∧WD.V (num M 0) x=num M w)
    (hf:wf3500 A P WD t 14 r A.zero)(hLeft:WD.V (num M 0) A.zero=num M 2)
    (hMiss:∀x,ltP A x col→WD.V (num M 0) (gridPos3452 A P x r 2)=A.zero)
    (hMark:WD.V (num M 0) (gridPos3452 A P col r 2)=num M 1)
    (hW0:WD.V (num M 0) (gridPos3452 A P col r 0)=num M w0)
    (hW1:WD.V (num M 0) (gridPos3452 A P col r 1)=num M w1)
    (hAction:pairAtI M WD.D.E (actionAtI M WD.D.q WD.D.b WD.rid (num M r)) (num M z)):
    wf3500 A P (patchData3500 A P (patchData3500 A P WD (gridPos3452 A P col r 0) (num M (z/2))) (gridPos3452 A P col r 1) (num M (z%2)))
      (A.add (A.add (A.add t (num M (3*r+4))) (A.mul (num M 16) col)) (num M 4)) 20 r (gridPos3452 A P col r 2):=by
  let t1:=A.add t (num M (3*r+4))
  let t2:=A.add t1 (A.mul (num M 16) col)
  have h2:leP A t2 WD.D.T:=le_trans A C _ _ _ (add_ge_left A _ _) hPaid
  have h1:leP A t1 WD.D.T:=le_trans A C _ _ _ (add_ge_left A _ _) h2
  have f1:=firstWriteInspection3500 A P WD t r hr h1 hLegal hf hLeft
  have f2:=actualWriteColumnSeek3500 A P WD t1 col r hr h2 hLegal f1 hMiss col (le_refl A C col)
  let p0:=gridPos3452 A P col r 0
  let p1:=gridPos3452 A P col r 1
  let p2:=gridPos3452 A P col r 2
  have hp01:A.succ p0=p1:=(gridPosAdjacent3452 A P col r 0).symm
  have hp12:A.succ p1=p2:=(gridPosAdjacent3452 A P col r 1).symm
  have ht0:=paidStep3460 A P t2 WD.D.T 0 4 (by decide) hPaid
  change ltP A (A.add t2 A.zero) WD.D.T at ht0
  rw [(C).add0] at ht0
  have f3:=writeHit3500 A P WD t2 p2 p1 r hr ht0 hp12 f2 hMark
  have htime1:A.add t2 (num M 1)=sc M t2:=by rw [addTimeSucc3460 A P t2 0];change sc M (A.add t2 A.zero)=_;rw [(C).add0]
  rw [←htime1] at f3
  have f4:=writeBack3500 A P WD (A.add t2 (num M 1)) p1 p0 r w1 hr hw1 (paidStep3460 A P t2 WD.D.T 1 4 (by decide) hPaid) hp01 f3 hW1
  rw [←addTimeSucc3460 A P t2 1] at f4
  have htime:A.succ (A.succ (A.add t2 (num M 2)))=A.add t2 (num M 4):=by rw [numSucc2973 A P 3,numSucc2973 A P 2,(C).addS,(C).addS]
  have f5:=actualWritePair3492 A P WD.D WD.rid (A.add t2 (num M 2)) p0 r w0 w1 z WD.V WD.hrid hr hw0 hw1 hz
    (htime.symm ▸ hPaid) hAction f4 hW0 (hp01.symm ▸ hW1) WD.hV
  rw [hp01,hp12,←addTimeSucc3460 A P t2 2,←addTimeSucc3460 A P t2 3] at f5
  exact f5
#print axioms actualWritePrefix3500
end ATG.PAResearch.D3500
