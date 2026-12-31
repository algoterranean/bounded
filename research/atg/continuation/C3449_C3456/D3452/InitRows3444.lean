import CoreSelect3444
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3388
open ATG.PAResearch.A3369 ATG.PAResearch.A3377
open Arithmetic (feval teval)
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

noncomputable def phaseOrdinal3444(q p:A.α)(side phase slot:Nat):A.α:=
    A.add (affineI3356 A P (addAff3356 (339477*side,18*side) (oldOff3364 phase)) q)
      (A.add (A.mul (num M (slotRad3364 phase)) p) (num M slot))
include P in
theorem oldOrdinalExact3444(q p:A.α)(side:Fin 3)(phase:Fin 27)(slot:Nat)
    (h:validShape3380 A P q (.old side phase slot p)):
    shapeAt3380 A P q (phaseOrdinal3444 A P q p side.val phase.val slot) (.old side phase slot p):=by
  refine ⟨h,?_⟩
  change phaseOrdinal3444 A P q p side.val phase.val slot=_
  unfold phaseOrdinal3444
  change _= A.add (affineI3356 A P (predictedOff3372 (27*side.val+phase.val)) q) _
  rw [oldIdxOff3380];rfl

def initWrite3444(slot:Nat):Nat:=
  ([2,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,2]:List Nat)[slot]?.getD 2
noncomputable def initCoreOut3444(q:A.α)(slot:Nat):RowVals A:=
  ⟨if slot<16 then num M (slot+1) else affineI3356 A P (oldOff3364 6) q,
    num M (initWrite3444 slot),num M 2,num M 1,num M (if slot<16 then 2 else 0),num M 1,A.zero⟩
include P in
theorem initOrdinal3444(q:A.α)(slot:Nat):
    phaseOrdinal3444 A P q A.zero 0 0 slot=num M slot:=by
  unfold phaseOrdinal3444
  change A.add (A.add (A.mul A.zero q) A.zero) (A.add (A.mul A.zero A.zero) (num M slot))=_
  rw [(C).mul0,(C).add0,zero_mul A C,zero_add A C,zero_add A C]

include P in
theorem initCoreRow3444(ρ:A.Env)(slot w:Nat)(hl:slot<17)(hw:w<3):
    CoreRel A P ρ (num M slot) (num M w) (num M 2) (initCoreOut3444 A P (ρ 2) slot):=by
  let x:=num M slot
  let c:=initCoreOut3444 A P (ρ 2) slot
  let η:=openEnv3380 A (coreEnv3444 A P ρ x w 2 c) A.zero A.zero
  apply coreCase3444 A P ρ x w 2 c (.old 0 0 slot A.zero) A.zero hw (by decide)
  · change shapeAt3380 A P (ρ 2) (num M slot) (.old 0 0 slot A.zero)
    rw [←initOrdinal3444 A P (ρ 2) slot]
    exact oldOrdinalExact3444 A P (ρ 2) A.zero 0 0 slot ⟨hl,rfl⟩
  · trivial
  · change feval E η (oldDispatch3364 0 0 slot w 2)
    have hd:oldDispatch3364 0 0 slot w 2=if slot<16 then outD3364 (st 0 0 0 (slot+1)) (initWrite3444 slot) 2 2 1 else outD3364 (st 0 6 0 0) 2 2 0 1:=rfl
    rw [hd]
    by_cases h:slot<16
    · rw [if_pos h]
      rw [outExact3364 A P]
      change c.d=teval E η (st 0 0 0 (slot+1))∧c.w0=num M (initWrite3444 slot)∧c.w1=num M 2∧c.im=num M 1∧c.m0=num M 2∧c.m1=num M 1∧c.out=num M 0
      rw [stExact3380 A P]
      change (if slot<16 then num M (slot+1) else affineI3356 A P (oldOff3364 6) (ρ 2))=
        A.add (A.add (A.mul A.zero (ρ 2)) A.zero) (A.add (A.mul A.zero A.zero) (num M (slot+1)))∧_
      simp [h,(C).mul0,(C).add0,zero_mul A C,zero_add A C,c,initCoreOut3444] <;> rfl
    · have he:slot=16:=by omega
      subst slot
      rw [if_neg (by decide : ¬16<16),outExact3364 A P]
      change c.d=teval E η (st 0 6 0 0)∧c.w0=num M 2∧c.w1=num M 2∧c.im=num M 1∧c.m0=num M 0∧c.m1=num M 1∧c.out=num M 0
      rw [stExact3380 A P]
      change affineI3356 A P (oldOff3364 6) (ρ 2)=
        A.add (affineI3356 A P (oldOff3364 6) (ρ 2)) (A.add (A.mul A.zero A.zero) A.zero)∧_
      rw [(C).mul0,(C).add0,(C).add0]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms oldOrdinalExact3444
#print axioms initOrdinal3444
#print axioms initCoreRow3444
end ATG.PAResearch.D3444
