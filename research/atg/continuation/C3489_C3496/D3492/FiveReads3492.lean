import OneTrack3484
import ReadAcc3492
import ReadBudget3492
import OriginalStep3452
namespace ATG.PAResearch.D3492
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 9000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual five read/rewind phases in sequence; each original source
-- trit is a fixed external finite member {0,1,2}, but physical columns,
-- times and source rows are arbitrary internal PA values. Each phase
-- executes actual native W_e, preserves all scratch/metadata/payload.
include P in
theorem actualReadFive3492(t srcQ srcB srcN srcT srcI SW cols:A.α)(V:A.α→A.α→A.α)(w:Nat→Nat)
    (hw:∀j,j<5→w j<3)(hRead:∀j,j<5→ readI M srcQ srcB srcN srcT srcI (num M j) (num M (w j)) SW)
    (hV:D.V=appendTape3476 A P cols V)
    (hg:GridMatches3452 A P srcQ srcB srcN srcT srcI SW cols (V (num M 0)))
    (hshape:shapeI2997 M srcQ srcB srcN srcT srcI SW)(hi:ltP A srcI cols)(hcut:∀p,ltP A p cols→leP A p srcT)
    (hPaid:leP A (A.add t (A.mul (readBudget3492 A P cols) (num M 5))) D.T)
    (hf:scanFrame3484 A P D t 4 0 A.zero):
    ∃time,leP A time (A.add t (A.mul (readBudget3492 A P cols) (num M 5)))∧
      scanFrame3484 A P D time 5 (accFive3444 (w 0) (w 1) (w 2) (w 3) (w 4)) A.zero:=by
  let K:=readBudget3492 A P cols
  let cap:=fun j:Nat=>A.add t (A.mul K (num M j))
  have hb:∀j:Nat,j≤5→leP A (cap j) D.T:=by
    intro j hj
    exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ (numMono2965 A P j 5 hj))) hPaid
  have hNext:∀j:Nat,A.add (cap j) K=cap (j+1):=by
    intro j;unfold cap
    rw [numSucc2973 A P,(C).mulS,add_assoc A C]
  have h:∀j:Nat,j≤5→∃time,leP A time (cap j)∧scanFrame3484 A P D time (if j<5 then 4 else 5) (slotAt3492 j (prefixAcc3492 w j)) A.zero:=by
    intro j
    induction j with
    | zero=>
      intro _
      have hcap:cap 0=t:=by unfold cap;change A.add t (A.mul K A.zero)=t;rw [(C).mul0,(C).add0]
      exact ⟨t,hcap.symm ▸ le_refl A C t,hf⟩
    | succ j ih=>
      intro hj
      have hj':j<5:=by omega
      obtain ⟨τ,hτ,hfr⟩:=ih (by omega)
      rw [if_pos hj'] at hfr
      let r:=slotAt3492 j (prefixAcc3492 w j)
      have ha:prefixAcc3492 w j<3^j:=prefixAccBound3492 w hw j (by omega)
      have hr:r<121:=slotAtBound3492 j _ hj' ha
      have hslot:readSlot3364 r=(j,prefixAcc3492 w j):=slotRead3492 j _ hj' ha
      have htK:leP A (A.add τ K) (cap (j+1)):=by
        rw [←hNext j];exact addBoth3492 A P _ _ _ _ hτ (le_refl A C K)
      have hcap:leP A (A.add τ K) D.T:=le_trans A C _ _ _ htK (hb (j+1) hj)
      have hbudget:=le_trans A C _ _ _ (readBudgetCap3492 A P τ cols j hj') hcap
      have hbudget':leP A (A.add (A.add (A.add (A.add τ (num M (3*(readSlot3364 r).1+4))) (A.mul (num M 16) cols)) (num M 4)) (gridEnd3452 A P (A.succ cols))) D.T:=by
        rw [hslot];exact hbudget
      obtain ⟨col,z,hcol,hz,hread,hres⟩:=actualTrackRead3484 A P D τ srcQ srcB srcN srcT srcI SW cols r hr V hV hg hshape hi hcut hbudget' hfr
      have hread':readI M srcQ srcB srcN srcT srcI (num M j) (num M z) SW:=by simpa [hslot] using hread
      have he:num M z=num M (w j):=originalReadUnique3452 A P srcQ srcB srcN srcT srcI SW (num M j) _ _ hshape (numeralLt A P j 5 hj') hread' (hRead j hj')
      have he':z=w j:=numInj2981 A P he
      subst z
      have hSlot:lowNextSlot3484 r (w j)=slotAt3492 (j+1) (prefixAcc3492 w (j+1)):=slotNext3492 j _ _ hj' ha (hw j hj')
      rw [hSlot] at hres
      rw [hslot] at hres
      have hphase:(if j<4 then (4:Fin 27) else 5)=(if j+1<5 then 4 else 5):=by
        by_cases h:j<4 <;> simp [h,show j+1<5↔j<4 by omega]
      rw [hphase] at hres
      refine ⟨_,?_,hres⟩
      exact le_trans A C _ _ _ (readBudgetEnd3492 A P τ cols col j hj' hcol) htK
  obtain ⟨time,ht,hf⟩:=h 5 (by decide)
  exact ⟨time,ht,by simpa [slotAt3492,accFive3492] using hf⟩

#print axioms actualReadFive3492
end ATG.PAResearch.D3492
