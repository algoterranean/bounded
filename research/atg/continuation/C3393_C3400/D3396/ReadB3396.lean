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
theorem phase10Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 10)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 10 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨9,by decide⟩ (15*slot+14) ⟨by simp [slotCount3364,slotRad3364];omega,hp⟩)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨11,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364];omega,hp⟩)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)

#print axioms phase10Dest3396

include P in
theorem phase11Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 11)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 11 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨12,by decide⟩ (slot) ⟨by simp [slotCount3364,slotRad3364];omega,hp⟩)

#print axioms phase11Dest3396

include P in
theorem phase12Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 12)(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:ltP A (ρ 7) (ρ 8)):
    DestLegal3388 A P ρ (oldDispatch3364 side 12 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨13,by decide⟩ (2*slot+w) ⟨by simp [slotCount3364,slotRad3364];omega,hp⟩)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)

#print axioms phase12Dest3396

end ATG.PAResearch.D3396
