import OneWrite3508
import TrackPatch3505
namespace ATG.PAResearch.D3508
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3500
open ATG.PAResearch.A3505
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual complete five-track write/move/rewind portion of selected
-- native source transition. Every phase mutates exactly one track and
-- its real marker. MixedGrid derives the remaining source's actual
-- old track packet and simultaneously preserves every processed next
-- track. Source workI and shape are for genuine original source W.
include P in
theorem actualFiveWrite3508(t srcN srcT srcI SW cols:A.α)
    (hgrid:GridMatches3452 A P WD.D.q WD.D.b srcN srcT srcI SW cols (WD.V (num M 0)))
    (hcols:ltP A (A.succ srcI) cols)(hcut:∀c,ltP A c cols→leP A c srcT)
    (hcur:shapeI2997 M WD.D.q WD.D.b srcN srcT srcI SW)
    (hnxt:shapeI2997 M WD.D.q WD.D.b srcN srcT (A.succ srcI) SW)
    (hwork:workI M WD.D.q WD.D.b srcN srcT srcI WD.rid WD.D.E SW)
    (hPaid:leP A (A.add t (A.mul (writeTrackBudget3508 A P cols) (num M 5))) WD.D.T)
    (hf:wf3500 A P WD t 14 0 A.zero):
    ∃(time:A.α)(V:A.α→A.α→A.α),
      leP A time (A.add t (A.mul (writeTrackBudget3508 A P cols) (num M 5)))∧
      GridMatches3452 A P WD.D.q WD.D.b srcN srcT (A.succ srcI) SW cols (V (num M 0))∧
      (∀x,V (num M 1) x=WD.V (num M 1) x)∧
      writeFrame3492 A P WD.D WD.rid time 26 0 A.zero V:=by
  let K:=writeTrackBudget3508 A P cols
  let cap:=fun j:Nat=>A.add t (A.mul K (num M j))
  have hb:∀j:Nat,j≤5→leP A (cap j) WD.D.T:=by
    intro j hj
    exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ (numMono2965 A P j 5 hj))) hPaid
  have hNext:∀j:Nat,A.add (cap j) K=cap (j+1):=by
    intro j;unfold cap;rw [numSucc2973 A P,(C).mulS,add_assoc A C]
  have step:∀j:Nat,j≤5→∃(time:A.α)(V:A.α→A.α→A.α),
      leP A time (cap j)∧
      MixedGrid3505 A P WD.D.q WD.D.b srcN srcT srcI SW cols j (V (num M 0))∧
      (∀x,V (num M 1) x=WD.V (num M 1) x)∧
      writeFrame3492 A P WD.D WD.rid time (if j<5 then 14 else 26) (if j<5 then j else 0) A.zero V:=by
    intro j
    induction j with
    | zero=>
      intro _
      have hcap:cap 0=t:=by unfold cap;change A.add t (A.mul K A.zero)=t;rw [(C).mul0,(C).add0]
      exact ⟨t,WD.V,hcap.symm ▸ le_refl A C t,mixedZero3505 A P _ _ _ _ _ _ _ _ hgrid,fun _=>rfl,hf⟩
    | succ j ih=>
      intro hj
      have hj':j<5:=by omega
      obtain ⟨τ,V,hτ,hm,hQuery,hfr⟩:=ih (by omega)
      rw [if_pos hj',if_pos hj'] at hfr
      let Wj:WriteData3500 A P:={WD with V:=V,hV:=(hQuery WD.D.h).trans WD.hV}
      obtain ⟨old,new,wr,mv,hwr,hmv,hold,hnew,_,_,hact,hmove,hcases,hfields⟩:=
        mixedTrackPacket3505 A P WD.D.q WD.D.b srcN srcT srcI WD.rid WD.D.E SW cols (V (num M 0)) (WD.V (num M 0)) j hj' hcols hcut hgrid hm hcur hnxt hwork
      have htK:leP A (A.add τ K) (cap (j+1)):=by
        rw [←hNext j];exact addBoth3492 A P _ _ _ _ hτ (le_refl A C K)
      have hcap:leP A (A.add τ K) WD.D.T:=le_trans A C _ _ _ htK (hb (j+1) hj)
      obtain ⟨hleft,hright,hbinary,htail,_⟩:=mixedBounds3505 A P WD.D.q WD.D.b srcN srcT srcI SW cols j (V (num M 0)) hm
      have hBounds:ScratchBounds3508 A P cols Wj.V:=⟨hleft,hright,hbinary,htail⟩
      obtain ⟨time,htime,hNextFrame⟩:=actualOneWrite3508 A P Wj τ cols old new j wr mv hj' hwr hmv hold hnew hcap hBounds hact hmove hcases
        (fun c hc=>(hfields c hc).1) hfr
      have hm':MixedGrid3505 A P WD.D.q WD.D.b srcN srcT srcI SW cols (j+1) (trackPatch3508 A P V old new j wr (num M 0)):=
        applyTrackPatch3505 A P WD.D.q WD.D.b srcN srcT srcI SW cols old new V j wr hj' hold hnew hm hfields
      have hphase:nextWritePhase3500 j=(if j+1<5 then 14 else 26):=by
        by_cases h:j<4 <;> simp [nextWritePhase3500,h,show j+1<5↔j<4 by omega]
      have hslot:nextWriteSlot3500 j=(if j+1<5 then j+1 else 0):=by
        by_cases h:j<4 <;> simp [nextWriteSlot3500,h,show j+1<5↔j<4 by omega]
      rw [hphase,hslot] at hNextFrame
      refine ⟨time,trackPatch3508 A P V old new j wr,le_trans A C _ _ _ htime htK,hm',?_,hNextFrame⟩
      intro x
      exact (trackPatchQuery3505 A P V old new x j wr).trans (hQuery x)
  obtain ⟨time,V,ht,hm,hQuery,hframe⟩:=step 5 (by decide)
  exact ⟨time,V,ht,mixedFive3505 A P _ _ _ _ _ _ _ _ hm,hQuery,hframe⟩
#print axioms actualFiveWrite3508
end ATG.PAResearch.D3508
