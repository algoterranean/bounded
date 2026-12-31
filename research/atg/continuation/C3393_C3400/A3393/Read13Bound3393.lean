import PhaseBound3385
namespace ATG.PAResearch.A3393
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3356 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3385
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "Q" q => affineI3356 A P (1018433,72) q

theorem readSlotLow(s z:Nat)(hs:s<121)(hz:z<3)(hi:(readSlot3364 s).1<4):
    (3^((readSlot3364 s).1+1)-1)/2+3*(readSlot3364 s).2+z<121:=by
  unfold readSlot3364 at *
  split_ifs at * <;> simp_all <;> omega

theorem readSlotHigh(s z:Nat)(hs:s<121)(hz:z<3)(hi:¬(readSlot3364 s).1<4):
    3*(readSlot3364 s).2+z<243:=by
  unfold readSlot3364 at *
  split_ifs at * <;> simp_all <;> omega

include P in
theorem phase13Dest3396 (ρ:A.Env)(s slot w v:Nat)(hs:s<3)(hslot:slot<slotCount3364 13)(hw:w<3)(hv:v<3)
    (hp:ltP A (ρ 7) (ρ 8)):DestOK A P ρ (oldDispatch3364 s 13 slot w v):=by
  have hslot':slot<242:=hslot
  have hold:slot/2<121:=by omega
  simp only [oldDispatch3364,Id.run,pure]
  split_ifs with hbad hbad2 hi
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · have hz:2*(slot%2)+w<3:=by simp_all
    have hh:=readSlotLow (slot/2) (2*(slot%2)+w) hold hz hi
    exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨s,hs⟩ ⟨7,by decide⟩ _ ⟨hh,hp⟩)
  · have hz:2*(slot%2)+w<3:=by simp_all
    have hh:=readSlotHigh (slot/2) (2*(slot%2)+w) hold hz hi
    exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨s,hs⟩ ⟨8,by decide⟩ _ ⟨hh,hp⟩)

#print axioms readSlotLow
#print axioms readSlotHigh
#print axioms phase13Dest3396
end ATG.PAResearch.A3393
