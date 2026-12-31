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
noncomputable def initRewind3460(q:A.α):A.α:=phaseOrdinal3444 A P q A.zero 0 6 0
noncomputable def initBoundary3460(q:A.α):A.α:=phaseOrdinal3444 A P q A.zero 0 1 0

include P in
theorem rewindAddr3460(q:A.α):initRewind3460 A P q=affineI3356 A P (oldOff3364 6) q:=by
  unfold initRewind3460 phaseOrdinal3444
  change A.add (affineI3356 A P (oldOff3364 6) q) (A.add (A.mul A.zero A.zero) A.zero)=_
  rw [(C).mul0,(C).add0,(C).add0]

include P in
theorem rewindBound3460(q:A.α):ltP A (initRewind3460 A P q) (coreCnt A P q):=by
  exact shapeAddressBound A P q _ (.old 0 6 0 A.zero) (oldOrdinalExact3444 A P q A.zero 0 6 0 ⟨by decide,rfl⟩)
include P in
theorem boundaryBound3460(q:A.α)(hq:ltP A A.zero q):ltP A (initBoundary3460 A P q) (coreCnt A P q):=by
  exact shapeAddressBound A P q _ (.old 0 1 0 A.zero) (oldOrdinalExact3444 A P q A.zero 0 1 0 ⟨by decide,hq⟩)
noncomputable def initRewindRow3460(q:A.α)(w:Nat):RowVals A:=
  ⟨if w=2 then initBoundary3460 A P q else initRewind3460 A P q,num M w,num M 2,num M 1,
    num M (if w=2 then 1 else 0),num M 1,A.zero⟩

-- Literal phase6, not a hypothetical sweep. If a trit2 is reached at
-- left scratch delimiter, state becomes original initial boundary.
include P in
theorem initRewindCore3460(ρ:A.Env)(w:Nat)(hw:w<3):
    CoreRel A P ρ (initRewind3460 A P (ρ 2)) (num M w) (num M 2) (initRewindRow3460 A P (ρ 2) w):=by
  let x:=initRewind3460 A P (ρ 2)
  let c:=initRewindRow3460 A P (ρ 2) w
  let η:=openEnv3380 A (coreEnv3444 A P ρ x w 2 c) A.zero A.zero
  apply coreCase3444 A P ρ x w 2 c (.old 0 6 0 A.zero) A.zero hw (by decide)
  · exact oldOrdinalExact3444 A P (ρ 2) A.zero 0 6 0 ⟨by decide,rfl⟩
  · trivial
  · change feval E η (oldDispatch3364 0 6 0 w 2)
    have h:oldDispatch3364 0 6 0 w 2=if w=2 then outD3364 (st 0 1 0 0) w 2 1 1 else outD3364 (st 0 6 0 0) w 2 0 1:=by
      by_cases hw:w=2 <;> simp [oldDispatch3364,goodSide,hw,Id.run,pure,Bind.bind]
    rw [h]
    by_cases h2:w=2
    · rw [if_pos h2,outExact3364 A P]
      change c.d=teval E η (st 0 1 0 0)∧c.w0=num M w∧c.w1=num M 2∧c.im=num M 1∧c.m0=num M 1∧c.m1=num M 1∧c.out=num M 0
      rw [stExact3380 A P]
      simp only [c,initRewindRow3460,if_pos h2,true_and]
      unfold initBoundary3460 phaseOrdinal3444
      -- rad of physical state 1 is 1, but provenance exactly zero.
      change A.add (affineI3356 A P (oldOff3364 1) (ρ 2)) (A.add (A.mul (num M 1) A.zero) A.zero)=
        A.add (affineI3356 A P (oldOff3364 1) (ρ 2)) (A.add (A.mul A.zero A.zero) A.zero)∧_
      rw [(C).mul0,(C).mul0];exact ⟨rfl,rfl⟩
    · rw [if_neg h2,outExact3364 A P]
      change c.d=teval E η (st 0 6 0 0)∧c.w0=num M w∧c.w1=num M 2∧c.im=num M 1∧c.m0=num M 0∧c.m1=num M 1∧c.out=num M 0
      rw [stExact3380 A P]
      exact ⟨by simp [c,initRewindRow3460,h2,initRewind3460,phaseOrdinal3444] <;> rfl,rfl,rfl,rfl,by simp [c,initRewindRow3460,h2],rfl,rfl⟩
#print axioms rewindAddr3460
#print axioms rewindBound3460
#print axioms boundaryBound3460
#print axioms initRewindCore3460
end ATG.PAResearch.D3460
