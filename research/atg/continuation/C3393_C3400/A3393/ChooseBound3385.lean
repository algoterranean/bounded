import DynamicBound3385
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3356 ATG.PAResearch.NativeDynamic2957
open Arithmetic (teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "Q" q => affineI3356 A P (1018433,72) q
include P in
theorem chooseRidBound (ρ:A.Env)(s slot v:Nat)(hs:s<3)(hslot:slot<243)(hv:v<3)(hg:goodSide s v=true)
    (hp:ltP A (ρ 7) (ρ 8)):
    ltP A (teval E ρ (scale3364 972 (243*virtual s v+slot) pT)) (A.mul (num M 972) (ρ 8)):=by
  have hvirt:virtual s v<4:=by
    unfold virtual goodSide at *
    split_ifs at hg ⊢ <;> simp_all <;> omega
  have hlocal:=numLt3380 A P _ 972 (by omega : 243*virtual s v+slot<972)
  have hh:=rowAddrBound2965 A P A.zero (num M 972) (ρ 8) (ρ 7) (num M (243*virtual s v+slot)) hp hlocal
  unfold rowAddr2965 at hh
  rw [zero_add A C,zero_add A C,mul_comm A C (ρ 7) _,mul_comm A C (ρ 8) _] at hh
  unfold scale3364 pT
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  exact hh

include P in
theorem chooseDestBound (ρ:A.Env)(s:Fin 3)(slot v:Nat)(hslot:slot<243)(hv:v<3)(hg:goodSide s.val v=true)
    (hp:ltP A (ρ 7) (ρ 8)):
    ltP A (teval E ρ (indexT3364 s.val 14 qT (.mul (coeffT3356 5) (scale3364 972 (243*virtual s.val v+slot) pT)))) (Q (ρ 8)):=by
  apply indexAnyBound A P ρ s ⟨14,by decide⟩
  have hh:=chooseRidBound A P ρ s.val slot v s.isLt hslot hv hg hp
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  change ltP A (A.mul (num M 5) (teval E ρ (scale3364 972 (243*virtual s.val v+slot) pT)))
    (A.add (A.mul (num M (5*972)) (ρ 8)) (num M 0))
  rw [show num M 0=A.zero by rfl,(C).add0,numMul2981 A P,mul_assoc A C]
  have hm:=mul_lt_mono_left A C _ _ (num M 5) (numLt3380 A P 0 5 (by decide)) hh
  exact hm

#print axioms chooseRidBound
#print axioms chooseDestBound
end ATG.PAResearch.A3385
