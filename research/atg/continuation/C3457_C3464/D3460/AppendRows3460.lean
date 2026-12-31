import InitRows3444
import TargetBound3385
namespace ATG.PAResearch.D3460
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.D3444
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Query marker side and scanned trit1 cannot change during grid scans;
-- side flag is retained. These are exact selected literal rows for any
-- internal source state, independent of the physical scratch size.
noncomputable def phaseOut3460(q s:A.α)(side phase slot wr v mv:Nat):RowVals A:=
  ⟨phaseOrdinal3444 A P q s side phase slot,num M wr,num M v,num M 1,num M mv,num M 1,A.zero⟩
include P in
theorem phaseOutExact3460(ρ:A.Env)(q s x:A.α)(side phase slot w v wr mv:Nat)
    (hQ:ρ 2=q):
    let c:=phaseOut3460 A P q s side phase slot wr v mv
    let η:=openEnv3380 A (coreEnv3444 A P ρ x w v c) s A.zero
    feval E η (outD3364 (st side phase (slotRad3364 phase) slot) wr v mv 1):=by
  dsimp
  rw [outExact3364 A P,stExact3380 A P]
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change phaseOrdinal3444 A P q s side phase slot=
    A.add (affineI3356 A P (addAff3356 (339477*side,18*side) (oldOff3364 phase)) (ρ 2))
      (A.add (A.mul (num M (slotRad3364 phase)) s) (num M slot))
  rw [hQ];rfl

include P in
theorem boundaryCore3460(ρ:A.Env)(s:A.α)(side:Fin 3)(v:Nat)
    (hs:ltP A s (ρ 2))(hv:v<3)(hg:goodSide side.val v=true):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val 1 0) (num M 2) (num M v)
      (phaseOut3460 A P (ρ 2) s side.val 2 0 2 v 2):=by
  let x:=phaseOrdinal3444 A P (ρ 2) s side.val 1 0
  let c:=phaseOut3460 A P (ρ 2) s side.val 2 0 2 v 2
  apply coreCase3444 A P ρ x 2 v c (.old side 1 0 s) A.zero (by decide) hv
  · exact oldOrdinalExact3444 A P (ρ 2) s side 1 0 ⟨by decide,hs⟩
  · trivial
  · have h:oldDispatch3364 side.val 1 0 2 v=outD3364 (st side.val 2 1 0) 2 v 2 1:=by
      simp [oldDispatch3364,hg,Id.run,pure,Bind.bind]
    change feval E (openEnv3380 A (coreEnv3444 A P ρ x 2 v c) s A.zero) (oldDispatch3364 side.val 1 0 2 v)
    rw [h]
    exact phaseOutExact3460 A P ρ (ρ 2) s x side.val 2 0 2 v 2 2 rfl

include P in
theorem rightCore3460(ρ:A.Env)(s:A.α)(side:Fin 3)(w v:Nat)
    (hs:ltP A s (ρ 2))(hw:w<3)(hv:v<3)(hg:goodSide side.val v=true):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val 2 0) (num M w) (num M v)
      (phaseOut3460 A P (ρ 2) s side.val (if w=2 then 3 else 2) 0 (if w=2 then 0 else w) v 2):=by
  let x:=phaseOrdinal3444 A P (ρ 2) s side.val 2 0
  let c:=phaseOut3460 A P (ρ 2) s side.val (if w=2 then 3 else 2) 0 (if w=2 then 0 else w) v 2
  apply coreCase3444 A P ρ x w v c (.old side 2 0 s) A.zero hw hv
  · exact oldOrdinalExact3444 A P (ρ 2) s side 2 0 ⟨by decide,hs⟩
  · trivial
  · have h:oldDispatch3364 side.val 2 0 w v=if w=2 then outD3364 (st side.val 3 15 0) 0 v 2 1 else outD3364 (st side.val 2 1 0) w v 2 1:=by
      by_cases he:w=2 <;> simp [oldDispatch3364,hg,he,Id.run,pure,Bind.bind]
    change feval E (openEnv3380 A (coreEnv3444 A P ρ x w v c) s A.zero) (oldDispatch3364 side.val 2 0 w v)
    rw [h]
    by_cases he:w=2
    · rw [if_pos he];simpa only [c,if_pos he] using phaseOutExact3460 A P ρ (ρ 2) s x side.val 3 0 w v 0 2 rfl
    · rw [if_neg he];simpa only [c,if_neg he] using phaseOutExact3460 A P ρ (ρ 2) s x side.val 2 0 w v w 2 rfl

include P in
theorem appendCore3460(ρ:A.Env)(s:A.α)(side:Fin 3)(slot w v:Nat)
    (hs:ltP A s (ρ 2))(hl:slot<15)(hw:w<3)(hv:v<3)(hg:goodSide side.val v=true):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val 3 slot) (num M w) (num M v)
      (phaseOut3460 A P (ρ 2) s side.val (if slot<14 then 3 else 7) (if slot<14 then slot+1 else 0)
        (if slot<14 then 0 else 2) v (if slot<14 then 2 else 0)):=by
  let x:=phaseOrdinal3444 A P (ρ 2) s side.val 3 slot
  let c:=phaseOut3460 A P (ρ 2) s side.val (if slot<14 then 3 else 7) (if slot<14 then slot+1 else 0)
        (if slot<14 then 0 else 2) v (if slot<14 then 2 else 0)
  apply coreCase3444 A P ρ x w v c (.old side 3 slot s) A.zero hw hv
  · exact oldOrdinalExact3444 A P (ρ 2) s side 3 slot ⟨hl,hs⟩
  · trivial
  · have h:oldDispatch3364 side.val 3 slot w v=if slot<14 then outD3364 (st side.val 3 15 (slot+1)) 0 v 2 1 else outD3364 (st side.val 7 121 0) 2 v 0 1:=by
      simp [oldDispatch3364,hg,Id.run,pure,Bind.bind]
    change feval E (openEnv3380 A (coreEnv3444 A P ρ x w v c) s A.zero) (oldDispatch3364 side.val 3 slot w v)
    rw [h]
    by_cases he:slot<14
    · rw [if_pos he];simpa only [c,if_pos he] using phaseOutExact3460 A P ρ (ρ 2) s x side.val 3 (slot+1) w v 0 2 rfl
    · rw [if_neg he];simpa only [c,if_neg he] using phaseOutExact3460 A P ρ (ρ 2) s x side.val 7 0 w v 2 0 rfl
#print axioms phaseOutExact3460
#print axioms boundaryCore3460
#print axioms rightCore3460
#print axioms appendCore3460
end ATG.PAResearch.D3460
