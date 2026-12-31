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
theorem phase00Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 0)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ρ 7=A.zero):
    DestLegal3388 A P ρ (oldDispatch3364 side 0 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨0,by decide⟩ (slot+1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨6,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase00Dest3396

include P in
theorem phase01Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 1)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 1 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨2,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)

#print axioms phase01Dest3396

include P in
theorem phase02Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 2)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 2 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨3,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨2,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase02Dest3396

include P in
theorem phase03Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 3)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 3 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨3,by decide⟩ (slot+1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨7,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase03Dest3396

include P in
theorem phase04Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 4)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 4 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  have htrack:=readTrackBound3388 slot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨9,by decide⟩ (15*slot+3*(readSlot3364 slot).1+2) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase04Dest3396

include P in
theorem phase06Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 6)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ρ 7=A.zero):
    DestLegal3388 A P ρ (oldDispatch3364 side 6 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafDest3388 A P ρ _ _ _ _ _ (zeroBoundary3388 A P ρ side hs hp hq)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨6,by decide⟩ (0) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase06Dest3396

include P in
theorem phase07Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 7)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 7 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨4,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨7,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase07Dest3396

include P in
theorem phase08Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 8)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 8 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨5,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨8,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase08Dest3396

include P in
theorem phase09Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 9)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 9 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨10,by decide⟩ (slot/15) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨9,by decide⟩ (slot-1) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)

#print axioms phase09Dest3396

end ATG.PAResearch.D3396
