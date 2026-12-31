import TargetBound3385
import BlockBound3372
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3356 ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "Q" q => affineI3356 A P (1018433,72) q
include P in
theorem arrAnyBound (ρ:A.Env)(m:Fin 2)(d:PATerm)
    (h:ltP A (teval E ρ d) (affineI3356 A P (1,2) (ρ 8))):
    ltP A (teval E ρ (arrT (2*m.val) d)) (Q (ρ 8)):=by
  apply shapeAddressBound A P _ _ (.arrive m (teval E ρ d))
  refine ⟨h,?_⟩
  unfold arrT
  simp only [Arithmetic.teval, affineTExact3356 A P]
  have hm:=m.isLt
  have he:predictedOff3372 (81+m.val)=(1018431+(2*m.val)/2,54+2*((2*m.val)/2)):=by
    have h0:¬81+m.val<81:=by omega
    have h1:81+m.val<83:=by omega
    simp [predictedOff3372,h0,h1]
  change _=A.add (affineI3356 A P (predictedOff3372 (81+m.val)) (ρ 8)) (teval E ρ d)
  rw [he]
  rfl

include P in
theorem indexAnyBound (ρ:A.Env)(s:Fin 3)(i:Fin 27)(d:PATerm)
    (h:ltP A (teval E ρ d) (affineI3356 A P (phaseProfile3372 i.val) (ρ 8))):
    ltP A (teval E ρ (indexT3364 s.val i.val qT d)) (Q (ρ 8)):=by
  let j:Fin 86:=⟨27*s.val+i.val,by have hs:=s.isLt;have hi:=i.isLt;omega⟩
  obtain ⟨post,hpost⟩:=coreSplit3380 j
  have h':ltP A (teval E ρ d) (affineI3356 A P (predictedSize3372 j.val) (ρ 8)):=by
    change ltP A _ (affineI3356 A P (predictedSize3372 (27*s.val+i.val)) _)
    rw [oldIdxSize3380];exact h
  have hb:=encodeCoreBlockBound3372 A P (ρ 8) (teval E ρ d)
    (coreBlocks3356.take j.val) post _ hpost h'
  rw [(coreTagTable3372 j).2] at hb
  change ltP A (A.add (affineI3356 A P (predictedOff3372 (27*s.val+i.val)) (ρ 8)) (teval E ρ d)) _ at hb
  rw [oldIdxOff3380] at hb
  unfold indexT3364
  simp only [Arithmetic.teval, affineTExact3356 A P]
  exact hb

include P in
theorem indexLiveBound (ρ:A.Env)(s:Fin 3)(d:PATerm)(h:ltP A (teval E ρ d) (ρ 8)):
    ltP A (teval E ρ (indexT3364 s.val 1 qT d)) (Q (ρ 8)):=by
  apply indexAnyBound A P ρ s ⟨1,by decide⟩ d
  change ltP A _ (A.add (A.mul (num M 1) (ρ 8)) (num M 0))
  rw [show num M 1=oneA A from zero_add A C _,one_mul A C,show num M 0=A.zero by rfl,(C).add0]
  exact h

-- Consequence of live/terminal source destination bound, arrival at either physical edge.
include P in
theorem arrSourceBound (ρ:A.Env)(m:Fin 2)(d:PATerm)(h:leP A (teval E ρ d) (A.succ (ρ 8))):
    ltP A (teval E ρ (arrT (2*m.val) d)) (Q (ρ 8)):=by
  apply arrAnyBound A P
  rw [arrivalSizeExact3380 A P]
  exact (lt_succ_le A C _ _).mpr h

#print axioms arrAnyBound
#print axioms indexAnyBound
#print axioms indexLiveBound
#print axioms arrSourceBound
end ATG.PAResearch.A3385
