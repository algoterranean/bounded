import WritePatch3500
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C

def countdownSlot3500(r m k:Nat):Nat:=30*r+15*(m/2)+k
theorem countdownDecode3500(r m k:Nat)(hm:m=0∨m=2)(hk:k<15):
    countdownSlot3500 r m k/30=r∧2*((countdownSlot3500 r m k%30)/15)=m∧countdownSlot3500 r m k%15=k:=by
  rcases hm with rfl|rfl <;> unfold countdownSlot3500 <;> omega

-- Actual phase21 counts the finite 15-trit physical head displacement,
-- retaining actual historical row provenance and chosen move direction.
include P in
theorem moveMore3500(i p p':A.α)(r m k w:Nat)(hr:r<5)(hm:m=0∨m=2)(hk:0<k∧k<15)(hw:w<2)
    (ht:ltP A i WD.D.T)
    (hMove:(m=0∧A.succ p'=p)∨(m=2∧p'=A.succ p))
    (hf:wf3500 A P WD i 21 (countdownSlot3500 r m k) p)
    (hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 21 (countdownSlot3500 r m (k-1)) p':=by
  obtain ⟨hr',hm',hk'⟩:=countdownDecode3500 r m k hm hk.2
  have hneq:w≠2:=by omega
  have hh:countdownSlot3500 r m k-1=countdownSlot3500 r m (k-1):=by unfold countdownSlot3500;omega
  apply wAdvance3500 A P WD i p p' 21 21 _ _ w m ht
  · exact ⟨by change countdownSlot3500 r m k<150;unfold countdownSlot3500;omega,WD.hrid⟩
  · exact ⟨by change countdownSlot3500 r m (k-1)<150;unfold countdownSlot3500;omega,WD.hrid⟩
  · decide
  · omega
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hr',hm',hk',hneq,hk.1,hh]
  · exact hMove.elim Or.inl (fun h=>Or.inr (Or.inr h))
  · exact hf
  · exact hW

include P in
theorem moveEnd3500(i p:A.α)(r m w:Nat)(hr:r<5)(hm:m=0∨m=2)(hw:w<2)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 21 (countdownSlot3500 r m 0) p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 23 r p:=by
  obtain ⟨hr',hm',hk'⟩:=countdownDecode3500 r m 0 hm (by decide)
  apply wAdvance3500 A P WD i p p 21 23 _ _ w 1 ht
  · exact ⟨by change countdownSlot3500 r m 0<150;unfold countdownSlot3500;omega,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · omega
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hr',hm',hk',show w≠2 by omega]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

-- Actual clamp: the leftward countdown sees physical left sentinel,
-- turns right, and phase22 counts to first-column marker.
include P in
theorem moveClamp3500(i p:A.α)(r k:Nat)(hr:r<5)(hk:k<15)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 21 (countdownSlot3500 r 0 k) p)(hW:WD.V (num M 0) p=num M 2):
    wf3500 A P WD (sc M i) 22 (15*r+3*r+2) (A.succ p):=by
  obtain ⟨hr',hm',hk'⟩:=countdownDecode3500 r 0 k (Or.inl rfl) hk
  apply wAdvance3500 A P WD i _ _ 21 22 _ _ 2 2 ht
  · exact ⟨by change countdownSlot3500 r 0 k<150;unfold countdownSlot3500;omega,WD.hrid⟩
  · exact ⟨by change 15*r+3*r+2<75;omega,WD.hrid⟩
  · decide
  · decide
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hr',hm',hk']
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem clampMore3500(i p:A.α)(r k w:Nat)(hr:r<5)(hk:0<k∧k<15)(hw:w<3)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 22 (15*r+k) p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 22 (15*r+(k-1)) (A.succ p):=by
  apply wAdvance3500 A P WD i _ _ 22 22 _ _ w 2 ht
  · exact ⟨by change 15*r+k<75;omega,WD.hrid⟩
  · exact ⟨by change 15*r+(k-1)<75;omega,WD.hrid⟩
  · decide
  · exact hw
  · have hk':(15*r+k)%15=k:=by omega
    have he:(15*r+k)-1=15*r+(k-1):=by omega
    simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hk',show k≠0 by omega,he]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem clampEnd3500(i p:A.α)(r w:Nat)(hr:r<5)(hw:w<3)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 22 (15*r) p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 23 r p:=by
  apply wAdvance3500 A P WD i p p 22 23 _ _ w 1 ht
  · exact ⟨by change 15*r<75;omega,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · exact hw
  · have hm:(15*r)%15=0:=by omega
    have hd:(15*r)/15=r:=by omega
    simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hm,hd]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

-- Actual phase23 sets exactly the target empty headmark and moves
-- left into rewind. It cannot set a second headmark without the
-- preceding clear/move path (proved separately).
include P in
theorem markSetCore3500(r:Nat)(hr:r<5):
    CoreRel A P (wrapParams A P WD.D.q WD.D.b WD.D.E WD.D.R)
      (phaseOrdinal3444 A P WD.D.q WD.rid WD.D.side.val 23 r) (num M 0) (num M WD.D.v)
      (phaseOut3460 A P WD.D.q WD.rid WD.D.side.val 25 r 1 WD.D.v 0):=by
  let D:=WD.D
  let ρ:=wrapParams A P D.q D.b D.E D.R
  let x:=phaseOrdinal3444 A P D.q WD.rid D.side.val 23 r
  let c:=phaseOut3460 A P D.q WD.rid D.side.val 25 r 1 D.v 0
  apply coreCase3444 A P ρ x 0 D.v c (.old D.side 23 r WD.rid) A.zero (by decide) D.hv
  · exact oldOrdinalExact3444 A P D.q WD.rid D.side 23 r ⟨hr,WD.hrid⟩
  · trivial
  · change feval X (openEnv3380 A (coreEnv3444 A P ρ x 0 D.v c) WD.rid A.zero) (oldDispatch3364 D.side.val 23 r 0 D.v)
    have h:oldDispatch3364 D.side.val 23 r 0 D.v=outD3364 (st D.side.val 25 5 r) 1 D.v 0 1:=by
      simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind]
    rw [h]
    exact phaseOutExact3460 A P ρ D.q WD.rid x D.side.val 25 r 0 D.v 1 0 rfl
include P in
theorem actualMarkSet3500(i p p':A.α)(r:Nat)(hr:r<5)(ht:ltP A i WD.D.T)(hp:A.succ p'=p)
    (hf:wf3500 A P WD i 23 r p)(hW:WD.V (num M 0) p=A.zero):
    wf3500 A P (patchData3500 A P WD p (num M 1)) (sc M i) 25 r p':=
  patchAdvance3500 A P WD i p p' 23 25 r r 0 1 0 ht ⟨hr,WD.hrid⟩ ⟨hr,WD.hrid⟩ (by decide)
    (markSetCore3500 A P WD r hr) (Or.inl ⟨rfl,hp⟩) hf hW

#print axioms countdownDecode3500
#print axioms moveMore3500
#print axioms moveEnd3500
#print axioms moveClamp3500
#print axioms clampMore3500
#print axioms clampEnd3500
#print axioms markSetCore3500
#print axioms actualMarkSet3500
end ATG.PAResearch.D3500
