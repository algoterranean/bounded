import WriteFrame3500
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

-- Arbitrary selected scratch write at actual internal position; one
-- real packed history transition, precise patch to scratch only.
include P in
theorem patchAdvance3500(i p p':A.α)(phase next:Fin 27)(slot slot' w wr mv:Nat)
    (ht:ltP A i WD.D.T)
    (hs:validShape3380 A P WD.D.q (.old WD.D.side phase slot WD.rid))
    (hs':validShape3380 A P WD.D.q (.old WD.D.side next slot' WD.rid))
    (hw:w<3)
    (hc:CoreRel A P (wrapParams A P WD.D.q WD.D.b WD.D.E WD.D.R)
      (phaseOrdinal3444 A P WD.D.q WD.rid WD.D.side.val phase.val slot) (num M w) (num M WD.D.v)
      (phaseOut3460 A P WD.D.q WD.rid WD.D.side.val next.val slot' wr WD.D.v mv))
    (hm:(mv=0∧A.succ p'=p)∨(mv=1∧p'=p)∨(mv=2∧p'=A.succ p))
    (hf:wf3500 A P WD i phase slot p)(hW:WD.V (num M 0) p=num M w):
    writeFrame3492 A P WD.D WD.rid (sc M i) next slot' p' (patchScratch3468 A WD.V p (num M wr)):=by
  let D:=WD.D
  let x:=phaseOrdinal3444 A P D.q WD.rid D.side.val phase.val slot
  let c:=phaseOut3460 A P D.q WD.rid D.side.val next.val slot' wr D.v mv
  let U:=patchScratch3468 A WD.V p (num M wr)
  have hx:=phaseLive3468 A P D.q WD.rid D.side phase slot hs
  have hd:=phaseLive3468 A P D.q WD.rid D.side next slot' hs'
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hSc0:WD.V (num M 0) (cursorHeads3468 A p D.h (num M 0))=num M w:=by simpa [cursorHeads3468,show num M 0=A.zero by rfl] using hW
  have hSc1:WD.V (num M 1) (cursorHeads3468 A p D.h (num M 1))=num M D.v:=by simpa [cursorHeads3468,hn] using WD.hV
  have hMove:∀j,ltP A j (num M 2)→moveI M (cursorHeads3468 A p D.h j) (cursorHeads3468 A p' D.h j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynMv,if_true,c,phaseOut3460]
      rcases hm with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P];exact h.symm)⟩
      · subst p';exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
      · subst p';exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
    · simp only [cursorHeads3468,dynMv,hn,if_false,c,phaseOut3460]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j a,ltP A j (num M 2)→leP A a D.T→
    (a=cursorHeads3468 A p D.h j→U j a=dynWr A c j)∧(a≠cursorHeads3468 A p D.h j→U j a=WD.V j a):=by
    intro j a hj ha
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynWr,U,patchScratch3468,c,phaseOut3460,if_true,true_and]
      exact ⟨fun he=>if_pos he,fun he=>if_neg he⟩
    · simp only [cursorHeads3468,dynWr,U,patchScratch3468,hn,if_false,false_and,c,phaseOut3460]
      refine ⟨?_,fun _=>trivial⟩;intro he;rw [he];exact WD.hV
  obtain ⟨hh,ho,hbits⟩:=silentCoreStep3452 A P D.q D.b D.E D.R D.n D.T i D.e D.W D.F D.ip D.k x
    (num M D.a) (num M w) (num M D.v) c (cursorHeads3468 A p D.h) (cursorHeads3468 A p' D.h) WD.V U
    D.ctx ht hx hd (numeralLt A P D.a 4 D.ha) (numeralLt A P w 3 hw) (numeralLt A P D.v 3 D.hv)
    hc rfl rfl hf.1 D.hIp D.hInput hSc0 hSc1 hMove hNew D.hk hf.2.1
  exact ⟨hh,ho,fun j hj=>(hf.2.2 j hj).trans (hbits j hj)⟩

-- Physical scratch patch preserves query symbol and source provenance.
include P in
theorem patchQuery3500(p val:A.α):
    patchScratch3468 A WD.V p val (num M 1) WD.D.h=num M WD.D.v:=by
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  simpa [patchScratch3468,hn] using WD.hV
noncomputable def patchData3500(p val:A.α):WriteData3500 A P:=
  { WD with V:=patchScratch3468 A WD.V p val, hV:=patchQuery3500 A P WD p val }

-- Real phase20 reads the historical source head-motion action, not
-- an externally asserted move. Non-stay clears current marker, enters
-- exact finite move countdown; stay leaves marker and rewinds.
def movePhase3500(m:Nat):Fin 27:=if m=1 then 25 else 21
def moveSlot3500(track m:Nat):Nat:=if m=1 then track else 30*track+15*(m/2)+14
def moveWritten3500(m:Nat):Nat:=if m=1 then 1 else 0
def moveDir3500(m:Nat):Nat:=if m=1 then 0 else m

include P in
theorem moveCore3500(track m:Nat)(hj:track<5)(hm:m<3)
    (hAction:pairAtI M WD.D.E (actionAtI M WD.D.q WD.D.b WD.rid (num M (6+track))) (num M m)):
    CoreRel A P (wrapParams A P WD.D.q WD.D.b WD.D.E WD.D.R)
      (phaseOrdinal3444 A P WD.D.q WD.rid WD.D.side.val 20 track) (num M 1) (num M WD.D.v)
      (phaseOut3460 A P WD.D.q WD.rid WD.D.side.val (movePhase3500 m).val (moveSlot3500 track m) (moveWritten3500 m) WD.D.v (moveDir3500 m)):=by
  let D:=WD.D
  let ρ:=wrapParams A P D.q D.b D.E D.R
  let x:=phaseOrdinal3444 A P D.q WD.rid D.side.val 20 track
  let c:=phaseOut3460 A P D.q WD.rid D.side.val (movePhase3500 m).val (moveSlot3500 track m) (moveWritten3500 m) D.v (moveDir3500 m)
  apply coreCase3444 A P ρ x 1 D.v c (.old D.side 20 track WD.rid) A.zero (by decide) D.hv
  · exact oldOrdinalExact3444 A P D.q WD.rid D.side 20 track ⟨hj,WD.hrid⟩
  · trivial
  · let η:=openEnv3380 A (coreEnv3444 A P ρ x 1 D.v c) WD.rid A.zero
    change feval X η (oldDispatch3364 D.side.val 20 track 1 D.v)
    have hh:oldDispatch3364 D.side.val 20 track 1 D.v=branchAction (6+track)
        (fun a=>if a=1 then outD3364 (st D.side.val 25 5 track) 1 D.v 0 1
          else outD3364 (st D.side.val 21 150 (30*track+15*(a/2)+14)) 0 D.v a 1):=by
      simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind]
    rw [hh,branchActionExact3364 A P]
    refine ⟨m,hm,hAction,?_⟩
    by_cases h:m=1
    · rw [if_pos h]
      simpa [η,c,slotRad3364,movePhase3500,moveSlot3500,moveWritten3500,moveDir3500,h] using phaseOutExact3460 A P ρ D.q WD.rid x D.side.val 25 track 1 D.v 1 0 rfl
    · rw [if_neg h]
      simpa [η,c,slotRad3364,movePhase3500,moveSlot3500,moveWritten3500,moveDir3500,h] using phaseOutExact3460 A P ρ D.q WD.rid x D.side.val 21 (30*track+15*(m/2)+14) 1 D.v 0 m rfl

include P in
theorem actualMoveStart3500(i p p':A.α)(track m:Nat)(hj:track<5)(hm:m<3)(ht:ltP A i WD.D.T)
    (hAction:pairAtI M WD.D.E (actionAtI M WD.D.q WD.D.b WD.rid (num M (6+track))) (num M m))
    (hMove:(moveDir3500 m=0∧A.succ p'=p)∨(moveDir3500 m=2∧p'=A.succ p))
    (hf:wf3500 A P WD i 20 track p)(hMark:WD.V (num M 0) p=num M 1):
    wf3500 A P (patchData3500 A P WD p (num M (moveWritten3500 m))) (sc M i) (movePhase3500 m) (moveSlot3500 track m) p':=by
  have hs':validShape3380 A P WD.D.q (.old WD.D.side (movePhase3500 m) (moveSlot3500 track m) WD.rid):=by
    by_cases h:m=1
    · simp [movePhase3500,moveSlot3500,h];exact ⟨hj,WD.hrid⟩
    · simp only [movePhase3500,moveSlot3500,if_neg h]
      exact ⟨by change 30*track+15*(m/2)+14<150;omega,WD.hrid⟩
  exact patchAdvance3500 A P WD i p p' 20 (movePhase3500 m) track _ 1 _ _ ht ⟨hj,WD.hrid⟩ hs' (by decide)
    (moveCore3500 A P WD track m hj hm hAction) (hMove.elim Or.inl (fun hh=>Or.inr (Or.inr hh))) hf hMark

#print axioms patchAdvance3500
#print axioms moveCore3500
#print axioms actualMoveStart3500
end ATG.PAResearch.D3500
