import GrownRead3484
import ReadLow3484
import ReadRewind3484
import ColumnSeek3484
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- A full read of one of five original source trits. Source head column
-- and actual trit are extracted from source native physical shape;
-- exact resulting W_e phase, same-grid preservation and paid runtime.
include P in
theorem actualTrackRead3484(t srcQ srcB srcN srcT srcI SW cols:A.α)(r:Nat)(hr:r<121)(V:A.α→A.α→A.α)
    (hV:D.V=appendTape3476 A P cols V)
    (hg:GridMatches3452 A P srcQ srcB srcN srcT srcI SW cols (V (num M 0)))
    (hshape:shapeI2997 M srcQ srcB srcN srcT srcI SW)(hi:ltP A srcI cols)(hcut:∀p,ltP A p cols→leP A p srcT)
    (hPaid:leP A (A.add (A.add (A.add (A.add t (num M (3*(readSlot3364 r).1+4))) (A.mul (num M 16) cols)) (num M 4)) (gridEnd3452 A P (A.succ cols))) D.T)
    (hf:scanFrame3484 A P D t 4 r A.zero):
    ∃ (col:A.α) (z:Nat),ltP A col cols∧z<3∧readI M srcQ srcB srcN srcT srcI (num M (readSlot3364 r).1) (num M z) SW∧
      scanFrame3484 A P D
        (A.add (A.add (A.add (A.add t (num M (3*(readSlot3364 r).1+4))) (A.mul (num M 16) col)) (num M 4))
          (A.succ (gridPos3452 A P col (readSlot3364 r).1 0)))
        (if (readSlot3364 r).1<4 then 4 else 5) (lowNextSlot3484 r z) A.zero:=by
  let j:=(readSlot3364 r).1
  have hj:j<5:=(readTrack3484 r hr).1
  obtain ⟨col,z,hcol,hz,hread,hMiss,hMark,hHi,hLo⟩:=grownSelected3484 A P srcQ srcB srcN srcT srcI SW cols V j hj hg hshape hi hcut
  obtain ⟨hLeft,hRight,hOld,hBlank,hTail,hBin,hQuery⟩:=appendGridFields3476 A P srcQ srcB srcN srcT srcI SW cols V hg
  have hLegal:∀x,leP A x D.T→∃w:Nat,w<3∧D.V (num M 0) x=num M w:=by
    intro x _;rw [hV];exact grownLegal3484 A P srcQ srcB srcN srcT srcI SW cols V hg x
  let t1:=A.add t (num M (3*j+4))
  let t2:=A.add t1 (A.mul (num M 16) col)
  let t3:=A.add t2 (num M 4)
  let p0:=gridPos3452 A P col j 0
  have hColLe:leP A col cols:=lt_le A _ _ hcol
  have h2:leP A t2 (A.add t1 (A.mul (num M 16) cols)):=add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ hColLe)
  have h3:leP A t3 (A.add (A.add t1 (A.mul (num M 16) cols)) (num M 4)):=by
    unfold t3;rw [add_comm A C t2,add_comm A C (A.add t1 _)];exact add_mono_left A C _ _ _ h2
  have hpp:leP A (A.succ p0) (gridEnd3452 A P (A.succ cols)):=
    (succ_le_lt A C _ _).mpr ((gridPosBound3452 A P col (A.succ cols) j 0 (lt_trans A C _ _ _ hcol (lt_self_succ A C cols)) hj (by decide)).2)
  have hp:leP A (A.add t3 (A.succ p0)) D.T:=by
    apply le_trans A C _ _ _ _ hPaid
    apply le_trans A C _ (A.add t3 (gridEnd3452 A P (A.succ cols))) _
    · exact add_mono_left A C _ _ _ hpp
    · rw [add_comm A C t3,add_comm A C (A.add (A.add t1 _) _)];exact add_mono_left A C _ _ _ h3
  have ht3:leP A t3 D.T:=le_trans A C _ _ _ (add_ge_left A _ _) hp
  have ht2:leP A t2 D.T:=le_trans A C _ _ _ (add_ge_left A _ _) ht3
  have ht1:leP A t1 D.T:=le_trans A C _ _ _ (add_ge_left A _ _) ht2
  have f1:=firstInspection3484 A P D t r hr ht1 hLegal hf (hV.symm ▸ hLeft)
  have f2:=actualColumnSeek3484 A P D t1 col r hr ht2 hLegal f1 (fun x hx=>hV.symm ▸ hMiss x hx) col (le_refl A C col)
  have f3:=actualReadHit3484 A P D t2 col r z hr hz ht3 f2 (hV.symm ▸ hMark) (hV.symm ▸ hHi) (hV.symm ▸ hLo)
  let last:Bool:=decide (¬j<4)
  have hphase:lowNextPhase3484 r=rewindPhase3484 last:=by
    unfold lowNextPhase3484 rewindPhase3484 last j
    by_cases hc:(readSlot3364 r).1<4 <;> simp [hc]
  have hslot:lowNextSlot3484 r z<(if last then 243 else 121):=by
    have hh:=lowNextBound3484 r z hr hz
    rw [hphase] at hh
    cases h:last <;> simpa [rewindPhase3484,h,slotCount3364,slotRad3364] using hh
  have hb:∀p,ltP A A.zero p→leP A p p0→D.V (num M 0) p=A.zero∨D.V (num M 0) p=num M 1:=by
    intro x hx hxp;rw [hV]
    exact hBin x hx (le_lt_trans A C _ _ _ hxp ((succ_le_lt A C _ _).mp hpp))
  rw [hphase] at f3
  have f4:=actualReadRewind3484 A P D t3 p0 last (lowNextSlot3484 r z) hslot hp f3 hb (hV.symm ▸ hLeft)
  refine ⟨col,z,hcol,hz,hread,?_⟩
  have hexit:rewindExit3484 last=(if j<4 then 4 else 5):=by
    unfold rewindExit3484 last
    by_cases h:j<4 <;> simp [h]
  rwa [hexit] at f4
#print axioms actualTrackRead3484
end ATG.PAResearch.D3484
