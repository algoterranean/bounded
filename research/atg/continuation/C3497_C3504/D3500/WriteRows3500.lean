import WriteFrame3500
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem beginWrite3500(i:A.α)(r:Nat)(hr:r<5)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 14 r A.zero)(hW:WD.V (num M 0) A.zero=num M 2):
    wf3500 A P WD (sc M i) 15 (15*r+3*r+2) (A.succ A.zero):=by
  apply wAdvance3500 A P WD i _ _ 14 15 r _ 2 2 ht
  · exact ⟨hr,WD.hrid⟩
  · refine ⟨?_,WD.hrid⟩
    change 15*r+3*r+2<75
    omega
  · decide
  · decide
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem skipWriteMore3500(i p:A.α)(r u w:Nat)(hr:r<5)(hu:0<u∧u<15)(hw:w<3)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 15 (15*r+u) p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 15 (15*r+(u-1)) (A.succ p):=by
  apply wAdvance3500 A P WD i _ _ 15 15 _ _ w 2 ht
  · exact ⟨by change 15*r+u<75;omega,WD.hrid⟩
  · exact ⟨by change 15*r+(u-1)<75;omega,WD.hrid⟩
  · decide
  · exact hw
  · have hk:(15*r+u)%15=u:=by omega
    have he:(15*r+u)-1=15*r+(u-1):=by omega
    simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hk,show u≠0 by omega,he]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem skipWriteEnd3500(i p:A.α)(r w:Nat)(hr:r<5)(hw:w<3)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 15 (15*r) p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 16 r p:=by
  apply wAdvance3500 A P WD i _ _ 15 16 _ _ w 1 ht
  · exact ⟨by change 15*r<75;omega,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · exact hw
  · have hmod:(15*r)%15=0:=by omega
    have hdiv:(15*r)/15=r:=by omega
    simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,hmod,hdiv]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem writeMiss3500(i p:A.α)(r:Nat)(hr:r<5)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 16 r p)(hW:WD.V (num M 0) p=A.zero):
    wf3500 A P WD (sc M i) 15 (15*r+14) (A.succ p):=by
  apply wAdvance3500 A P WD i _ _ 16 15 _ _ 0 2 ht
  · exact ⟨hr,WD.hrid⟩
  · exact ⟨by change 15*r+14<75;omega,WD.hrid⟩
  · decide
  · decide
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

include P in
theorem writeHit3500(i p p':A.α)(r:Nat)(hr:r<5)(ht:ltP A i WD.D.T)
    (hp:A.succ p'=p)(hf:wf3500 A P WD i 16 r p)(hW:WD.V (num M 0) p=num M 1):
    wf3500 A P WD (sc M i) 17 r p':=by
  apply wAdvance3500 A P WD i _ _ 16 17 _ _ 1 0 ht
  · exact ⟨hr,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · decide
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inl ⟨rfl,hp⟩
  · exact hf
  · exact hW

include P in
theorem writeBack3500(i p p':A.α)(r w:Nat)(hr:r<5)(hw:w<3)(ht:ltP A i WD.D.T)
    (hp:A.succ p'=p)(hf:wf3500 A P WD i 17 r p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 18 r p':=by
  apply wAdvance3500 A P WD i _ _ 17 18 _ _ w 0 ht
  · exact ⟨hr,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · exact hw
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inl ⟨rfl,hp⟩
  · exact hf
  · exact hW

#print axioms beginWrite3500
#print axioms skipWriteMore3500
#print axioms skipWriteEnd3500
#print axioms writeMiss3500
#print axioms writeHit3500
#print axioms writeBack3500
end ATG.PAResearch.D3500
