import MarkerMove3508
namespace ATG.PAResearch.D3508
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3500
open ATG.PAResearch.L2581
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 11000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def writeSeekBudget3508(cols:A.α):A.α:=
  A.add (A.add (num M 16) (A.mul (num M 16) cols)) (num M 4)
noncomputable def writeTrackBudget3508(cols:A.α):A.α:=
  A.add (A.add (writeSeekBudget3508 A P cols) (num M 32)) (A.add (gridEnd3452 A P cols) (num M 2))
include P in
theorem writeSeekCap3508(t cols old:A.α)(r:Nat)(hr:r<5)(ho:ltP A old cols):
    leP A (A.add (A.add (A.add t (num M (3*r+4))) (A.mul (num M 16) old)) (num M 4)) (A.add t (writeSeekBudget3508 A P cols)):=by
  unfold writeSeekBudget3508
  simp only [add_assoc A C]
  apply addBoth3492 A P _ _ _ _ (le_refl A C _)
  apply addBoth3492 A P _ _ _ _ (numMono2965 A P _ _ (by omega))
  exact addBoth3492 A P _ _ _ _ (mul_mono_left A C _ _ _ (lt_le A _ _ ho)) (le_refl A C _)

-- The complete actual physical write operation for one track,
-- from origin phase14 through exact source write and head motion,
-- including true left clamp, to the next-track/finish origin. The
-- final scratch function is exactly the canonical source track patch.
include P in
theorem actualOneWrite3508(t cols old new:A.α)(r wr mv:Nat)(hr:r<5)(hw:wr<3)(hm:mv<3)
    (ho:ltP A old cols)(hn:ltP A new cols)
    (hPaid:leP A (A.add t (writeTrackBudget3508 A P cols)) WD.D.T)
    (hBounds:ScratchBounds3508 A P cols WD.V)
    (hWrite:pairAtI M WD.D.E (actionAtI M WD.D.q WD.D.b WD.rid (num M r)) (num M wr))
    (hMove:pairAtI M WD.D.E (actionAtI M WD.D.q WD.D.b WD.rid (num M (6+r))) (num M mv))
    (hCases:(mv=0∧((old=A.zero∧new=A.zero)∨old=A.succ new))∨(mv=1∧old=new)∨(mv=2∧new=A.succ old))
    (hMarker:∀c,ltP A c cols→WD.V (num M 0) (gridPos3452 A P c r 2)=(if c=old then num M 1 else A.zero))
    (hf:wf3500 A P WD t 14 r A.zero):
    ∃time,leP A time (A.add t (writeTrackBudget3508 A P cols))∧
      writeFrame3492 A P WD.D WD.rid time (nextWritePhase3500 r) (nextWriteSlot3500 r) A.zero (trackPatch3508 A P WD.V old new r wr):=by
  let p0:=gridPos3452 A P old r 0
  let p1:=gridPos3452 A P old r 1
  let p2:=gridPos3452 A P old r 2
  let q1:=gridPos3452 A P new r 1
  let q2:=gridPos3452 A P new r 2
  let WD1:=patchData3500 A P (patchData3500 A P WD p0 (num M (wr/2))) p1 (num M (wr%2))
  let WD2:=patchData3500 A P (patchData3500 A P WD1 p2 A.zero) q2 (num M 1)
  have hp0:=gridPosBound3452 A P old cols r 0 ho hr (by decide)
  have hp1:=gridPosBound3452 A P old cols r 1 ho hr (by decide)
  have hq1:=gridPosBound3452 A P new cols r 1 hn hr (by decide)
  have hb1:ScratchBounds3508 A P cols WD1.V:=scratchBinaryPatch3508 A P cols p1 (wr%2) _
    (scratchBinaryPatch3508 A P cols p0 (wr/2) _ hBounds hp0.1 hp0.2 (by omega)) hp1.1 hp1.2 (by omega)
  have hb2:ScratchBounds3508 A P cols WD2.V:=trackPatchBounds3508 A P cols old new r wr WD.V hBounds ho hn hr hw
  have hm1:∀c,ltP A c cols→WD1.V (num M 0) (gridPos3452 A P c r 2)=(if c=old then num M 1 else A.zero):=by
    intro c hc
    have hne0:gridPos3452 A P c r 2≠p0:=fun he=>by have hh:2=0:=(gridPosInject3452 A P c old r r 2 0 hr hr (by decide) (by decide) he).2.2;omega
    have hne1:gridPos3452 A P c r 2≠p1:=fun he=>by have hh:2=1:=(gridPosInject3452 A P c old r r 2 1 hr hr (by decide) (by decide) he).2.2;omega
    change patchScratch3468 A (patchScratch3468 A WD.V p0 (num M (wr/2))) p1 (num M (wr%2)) (num M 0) (gridPos3452 A P c r 2)=_
    rw [patchReadOther3508 A P _ _ _ _ hne1,patchReadOther3508 A P _ _ _ _ hne0]
    exact hMarker c hc
  obtain ⟨w0,hw0,hv0⟩:=scratchLegal3508 A P cols WD.V hBounds p0
  obtain ⟨w1,hw1,hv1⟩:=scratchLegal3508 A P cols WD.V hBounds p1
  have hMiss:∀c,ltP A c old→WD.V (num M 0) (gridPos3452 A P c r 2)=A.zero:=by
    intro c hc
    have hne:c≠old:=fun he=>by rw [he] at hc;exact lt_irrefl A C _ hc
    rw [hMarker c (lt_trans A C _ _ _ hc ho),if_neg hne]
  have hMark:WD.V (num M 0) p2=num M 1:=by rw [hMarker old ho,if_pos rfl]
  let K:=writeTrackBudget3508 A P cols
  let K0:=writeSeekBudget3508 A P cols
  let t1:=A.add (A.add (A.add t (num M (3*r+4))) (A.mul (num M 16) old)) (num M 4)
  let cap1:=A.add t K0
  let cap2:=A.add cap1 (num M 32)
  have hcapEq:A.add cap2 (A.add (gridEnd3452 A P cols) (num M 2))=A.add t K:=by
    unfold cap2 cap1 K K0 writeTrackBudget3508; simp only [add_assoc A C]
  have hcap2:leP A cap2 (A.add t K):=hcapEq ▸ add_ge_left A _ _
  have hcap1:leP A cap1 (A.add t K):=le_trans A C _ _ _ (add_ge_left A _ _) hcap2
  have ht1:leP A t1 cap1:=writeSeekCap3508 A P t cols old r hr ho
  have hPaid1:leP A t1 WD.D.T:=le_trans A C _ _ _ ht1 (le_trans A C _ _ _ hcap1 hPaid)
  have f1:=actualWritePrefix3500 A P WD t old r w0 w1 wr hr hw0 hw1 hw hPaid1 (fun x _=>scratchLegal3508 A P cols _ hBounds x)
    hf hBounds.1 hMiss hMark hv0 hv1 hWrite
  have hPaid2:leP A (A.add t1 (num M 32)) WD.D.T:=le_trans A C _ _ _ (addBoth3492 A P _ _ _ _ ht1 (le_refl A C _)) (le_trans A C _ _ _ hcap2 hPaid)
  obtain ⟨time,htime,f2⟩:=actualMarkerMove3508 A P WD1 t1 cols old new r mv hr hm ho hn hPaid2 hb1 hMove hCases hm1 f1
  have htime':leP A time cap2:=le_trans A C _ _ _ htime (addBoth3492 A P _ _ _ _ ht1 (le_refl A C _))
  have hBin:∀p,ltP A A.zero p→leP A p q1→WD2.V (num M 0) p=A.zero∨WD2.V (num M 0) p=num M 1:=by
    intro p hp hp'
    exact hb2.2.2.1 p hp (le_lt_trans A C _ _ _ hp' hq1.2)
  have htEnd:leP A (A.succ (A.add time (A.succ q1))) (A.add t K):=by
    have htBound:leP A (A.succ q1) (gridEnd3452 A P cols):=(succ_le_lt A C _ _).mpr hq1.2
    have hh:leP A (A.add time (A.succ q1)) (A.add cap2 (gridEnd3452 A P cols)):=addBoth3492 A P _ _ _ _ htime' htBound
    have hs:=succ_mono A P _ _ hh
    have hmore:leP A (A.succ (A.add cap2 (gridEnd3452 A P cols))) (A.add cap2 (A.add (gridEnd3452 A P cols) (num M 2))):=by
      have he:A.succ (A.add cap2 (gridEnd3452 A P cols))=A.add cap2 (A.add (gridEnd3452 A P cols) (num M 1)):=by
        rw [numSucc2973 A P 0]
        change A.succ (A.add cap2 (gridEnd3452 A P cols))=A.add cap2 (A.add (gridEnd3452 A P cols) (A.succ A.zero))
        rw [(C).addS,(C).add0,(C).addS]
      rw [he]
      exact addBoth3492 A P _ _ _ _ (le_refl A C _) (addBoth3492 A P _ _ _ _ (le_refl A C _) (numMono2965 A P 1 2 (by decide)))
    rw [hcapEq] at hmore
    exact le_trans A C _ _ _ hs hmore
  have f3:=actualWriteRewind3500 A P WD2 time q1 r hr (le_trans A C _ _ _ htEnd hPaid) f2 hBin hb2.1
  exact ⟨_,htEnd,f3⟩
#print axioms writeSeekCap3508
#print axioms actualOneWrite3508
end ATG.PAResearch.D3508
