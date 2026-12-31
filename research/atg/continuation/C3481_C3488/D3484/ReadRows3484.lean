import ScanFrame3484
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

theorem readTrack3484(r:Nat)(hr:r<121):
    (readSlot3364 r).1<5∧(readSlot3364 r).2<3^(readSlot3364 r).1:=by
  interval_cases r <;> decide

-- Scope: actual finite read slot r, arbitrary internal old source state,
-- physical head position, real W_e. No presumed macro recurrence.
include P in
theorem beginRead3484(i:A.α)(r:Nat)(hr:r<121)(ht:ltP A i D.T)
    (hf:scanFrame3484 A P D i 4 r A.zero)(hW:D.V (num M 0) A.zero=num M 2):
    scanFrame3484 A P D (sc M i) 9 (15*r+3*(readSlot3364 r).1+2) (A.succ A.zero):=by
  apply scanAdvance3484 A P D i _ _ 4 9 r _ 2 2 ht
  · exact ⟨hr,D.hs⟩
  · refine ⟨?_,D.hs⟩
    change 15*r+3*(readSlot3364 r).1+2<1815
    have h:=readTrack3484 r hr;omega
  · decide
  · decide
  · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem skipReadMore3484(i p:A.α)(r u w:Nat)(hr:r<121)(hu:0<u∧u<15)(hw:w<3)(ht:ltP A i D.T)
    (hf:scanFrame3484 A P D i 9 (15*r+u) p)(hW:D.V (num M 0) p=num M w):
    scanFrame3484 A P D (sc M i) 9 (15*r+(u-1)) (A.succ p):=by
  apply scanAdvance3484 A P D i _ _ 9 9 _ _ w 2 ht
  · exact ⟨by change 15*r+u<1815;omega,D.hs⟩
  · exact ⟨by change 15*r+(u-1)<1815;omega,D.hs⟩
  · decide
  · exact hw
  · have hk:(15*r+u)%15=u:=by omega
    have he:(15*r+u)-1=15*r+(u-1):=by omega
    simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364,hk,show u≠0 by omega,he]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem skipReadEnd3484(i p:A.α)(r w:Nat)(hr:r<121)(hw:w<3)(ht:ltP A i D.T)
    (hf:scanFrame3484 A P D i 9 (15*r) p)(hW:D.V (num M 0) p=num M w):
    scanFrame3484 A P D (sc M i) 10 r p:=by
  apply scanAdvance3484 A P D i _ _ 9 10 _ _ w 1 ht
  · exact ⟨by change 15*r<1815;omega,D.hs⟩
  · exact ⟨hr,D.hs⟩
  · decide
  · exact hw
  · have hmod:(15*r)%15=0:=by omega
    have hdiv:(15*r)/15=r:=by omega
    simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364,hmod,hdiv]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem markerMiss3484(i p:A.α)(r:Nat)(hr:r<121)(ht:ltP A i D.T)
    (hf:scanFrame3484 A P D i 10 r p)(hW:D.V (num M 0) p=A.zero):
    scanFrame3484 A P D (sc M i) 9 (15*r+14) (A.succ p):=by
  apply scanAdvance3484 A P D i _ _ 10 9 _ _ 0 2 ht
  · exact ⟨hr,D.hs⟩
  · exact ⟨by change 15*r+14<1815;omega,D.hs⟩
  · decide
  · decide
  · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem markerHit3484(i p p':A.α)(r:Nat)(hr:r<121)(ht:ltP A i D.T)
    (hp:A.succ p'=p)(hf:scanFrame3484 A P D i 10 r p)(hW:D.V (num M 0) p=num M 1):
    scanFrame3484 A P D (sc M i) 11 r p':=by
  apply scanAdvance3484 A P D i _ _ 10 11 _ _ 1 0 ht
  · exact ⟨hr,D.hs⟩
  · exact ⟨hr,D.hs⟩
  · decide
  · decide
  · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inl ⟨rfl,hp⟩
  · exact hf
  · exact hW

include P in
theorem readBack3484(i p p':A.α)(r w:Nat)(hr:r<121)(hw:w<3)(ht:ltP A i D.T)
    (hp:A.succ p'=p)(hf:scanFrame3484 A P D i 11 r p)(hW:D.V (num M 0) p=num M w):
    scanFrame3484 A P D (sc M i) 12 r p':=by
  apply scanAdvance3484 A P D i _ _ 11 12 _ _ w 0 ht
  · exact ⟨hr,D.hs⟩
  · exact ⟨hr,D.hs⟩
  · decide
  · exact hw
  · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inl ⟨rfl,hp⟩
  · exact hf
  · exact hW

include P in
theorem readHigh3484(i p:A.α)(r w:Nat)(hr:r<121)(hw:w<2)(ht:ltP A i D.T)
    (hf:scanFrame3484 A P D i 12 r p)(hW:D.V (num M 0) p=num M w):
    scanFrame3484 A P D (sc M i) 13 (2*r+w) (A.succ p):=by
  apply scanAdvance3484 A P D i _ _ 12 13 _ _ w 2 ht
  · exact ⟨hr,D.hs⟩
  · exact ⟨by change 2*r+w<242;omega,D.hs⟩
  · decide
  · omega
  · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364,hw]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

#print axioms readTrack3484
#print axioms beginRead3484
#print axioms skipReadMore3484
#print axioms skipReadEnd3484
#print axioms markerMiss3484
#print axioms markerHit3484
#print axioms readBack3484
#print axioms readHigh3484
end ATG.PAResearch.D3484
