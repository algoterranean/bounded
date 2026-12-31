import ReadRows3484
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def lowNextPhase3484(r:Nat):Fin 27:=if (readSlot3364 r).1<4 then 7 else 8
def lowNextSlot3484(r z:Nat):Nat:=
  let (i,t):=readSlot3364 r
  if i<4 then (3^(i+1)-1)/2+3*t+z else 3*t+z

theorem lowNextBound3484(r z:Nat)(hr:r<121)(hz:z<3):
    lowNextSlot3484 r z<slotCount3364 (lowNextPhase3484 r).val:=by
  interval_cases z <;> interval_cases r <;> decide

-- Read the low bit in the actual slot 2*r+hi. The selected source
-- trit z=2*hi+lo is appended to the saved ternary accumulator.
include P in
theorem readLow3484(i p p':A.α)(r hi lo:Nat)(hr:r<121)(hhi:hi<2)(hlo:lo<2)(hz:2*hi+lo<3)(ht:ltP A i D.T)
    (hp:A.succ p'=p)(hf:scanFrame3484 A P D i 13 (2*r+hi) p)(hW:D.V (num M 0) p=num M lo):
    scanFrame3484 A P D (sc M i) (lowNextPhase3484 r) (lowNextSlot3484 r (2*hi+lo)) p':=by
  apply scanAdvance3484 A P D i _ _ 13 _ _ _ lo 0 ht
  · exact ⟨by change 2*r+hi<242;omega,D.hs⟩
  · -- phases 7/8 are both source-state-parameterized
    unfold lowNextPhase3484
    have h:=lowNextBound3484 r (2*hi+lo) hr hz
    unfold lowNextPhase3484 at h
    by_cases hc:(readSlot3364 r).1<4
    · rw [if_pos hc] at h ⊢
      exact ⟨h,D.hs⟩
    · rw [if_neg hc] at h ⊢
      exact ⟨h,D.hs⟩
  · decide
  · omega
  · have hmod:(2*r+hi)%2=hi:=by omega
    have hdiv:(2*r+hi)/2=r:=by omega
    simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364,hmod,hdiv,show ¬lo≥2 by omega,show ¬2*hi+lo≥3 by omega,lowNextSlot3484,lowNextPhase3484] <;> split <;> rfl
  · exact Or.inl ⟨rfl,hp⟩
  · exact hf
  · exact hW

-- Exact local four-step hit/read-high/read-low path in the actual
-- grid, including both source data bits and unchanged scratch.
include P in
theorem actualReadHit3484(t col:A.α)(r z:Nat)(hr:r<121)(hz:z<3)
    (hPaid:leP A (A.add t (num M 4)) D.T)
    (hf:scanFrame3484 A P D t 10 r (gridPos3452 A P col (readSlot3364 r).1 2))
    (hMark:D.V (num M 0) (gridPos3452 A P col (readSlot3364 r).1 2)=num M 1)
    (hHi:D.V (num M 0) (gridPos3452 A P col (readSlot3364 r).1 0)=num M (z/2))
    (hLo:D.V (num M 0) (gridPos3452 A P col (readSlot3364 r).1 1)=num M (z%2)):
    scanFrame3484 A P D (A.add t (num M 4)) (lowNextPhase3484 r) (lowNextSlot3484 r z)
      (gridPos3452 A P col (readSlot3364 r).1 0):=by
  let j:=(readSlot3364 r).1
  let p0:=gridPos3452 A P col j 0
  let p1:=gridPos3452 A P col j 1
  let p2:=gridPos3452 A P col j 2
  have h01:A.succ p0=p1:=(gridPosAdjacent3452 A P col j 0).symm
  have h12:A.succ p1=p2:=(gridPosAdjacent3452 A P col j 1).symm
  have ht:∀l:Nat,l<4→ltP A (A.add t (num M l)) D.T:=fun l hl=>paidStep3460 A P t D.T l 4 hl hPaid
  have h0:ltP A t D.T:=by have hh:=ht 0 (by decide);change ltP A (A.add t A.zero) D.T at hh;rw [(C).add0] at hh;exact hh
  have h1:=markerHit3484 A P D t p2 p1 r hr h0 h12 hf hMark
  have htime1:A.add t (num M 1)=sc M t:=by rw [addTimeSucc3460 A P t 0];change sc M (A.add t A.zero)=_;rw [(C).add0]
  rw [←htime1] at h1
  have h2:=readBack3484 A P D (A.add t (num M 1)) p1 p0 r (z%2) hr (by omega) (ht 1 (by decide)) h01 h1 hLo
  rw [←addTimeSucc3460 A P t 1] at h2
  have h3:=readHigh3484 A P D (A.add t (num M 2)) p0 r (z/2) hr (by omega) (ht 2 (by decide)) h2 hHi
  rw [←addTimeSucc3460 A P t 2,h01] at h3
  have he:2*(z/2)+z%2=z:=by omega
  have h4:=readLow3484 A P D (A.add t (num M 3)) p1 p0 r (z/2) (z%2) hr (by omega) (by omega) (by omega) (ht 3 (by decide)) h01 h3 hLo
  rw [←addTimeSucc3460 A P t 3,he] at h4
  exact h4
#print axioms lowNextBound3484
#print axioms readLow3484
#print axioms actualReadHit3484
end ATG.PAResearch.D3484
