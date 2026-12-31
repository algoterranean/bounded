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
theorem phase21Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 21)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 21 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨22,by decide⟩ (15*(slot/30)+3*(slot/30)+2) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨21,by decide⟩ (slot-1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨23,by decide⟩ (slot/30) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase21Dest3396

include P in
theorem phase22Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 22)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 22 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨23,by decide⟩ (slot/15) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨22,by decide⟩ (slot-1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase22Dest3396

include P in
theorem phase23Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 23)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 23 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨25,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)

#print axioms phase23Dest3396

include P in
theorem phase24Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 24)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 24 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨14,by decide⟩ (slot+1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨26,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase24Dest3396

include P in
theorem phase25Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 25)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    DestLegal3388 A P ρ (oldDispatch3364 side 25 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨24,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨25,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase25Dest3396

end ATG.PAResearch.D3396
