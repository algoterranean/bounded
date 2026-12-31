import StaticBase3396
import PhaseBound3385
namespace ATG.PAResearch.D3396
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380
open ATG.PAResearch.D3388 ATG.PAResearch.A3385
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem phase14Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 14)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 14 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨15,by decide⟩ (15*slot+3*slot+2) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase14Dest3396

include P in
theorem phase15Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 15)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 15 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨16,by decide⟩ (slot/15) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨15,by decide⟩ (slot-1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase15Dest3396

include P in
theorem phase16Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 16)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 16 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨15,by decide⟩ (15*slot+14) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨17,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)

#print axioms phase16Dest3396

include P in
theorem phase17Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 17)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 17 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨18,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase17Dest3396

include P in
theorem phase18Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 18)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 18 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · apply branchDest3388 A P ρ slot
    intro a ha
    exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨19,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase18Dest3396

include P in
theorem phase19Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 19)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 19 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · apply branchDest3388 A P ρ slot
    intro a ha
    exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨20,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase19Dest3396

include P in
theorem phase20Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 20)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 20 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · apply branchDest3388 A P ρ (6+slot)
    intro a ha
    split_ifs
    · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨25,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
    · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨21,by decide⟩ (30*slot+15*(a/2)+14) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase20Dest3396

end ATG.PAResearch.D3396
