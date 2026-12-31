import ShapeCase3380
import BlockBound3372
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3356 ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "Q" q => affineI3356 A P (1018433,72) q
include P in
theorem shapeAddressBound (q x:A.α)(s:Shape3380 A.α)(hs:shapeAt3380 A P q x s):
    ltP A x (Q q):=by
  obtain ⟨post,hpost⟩:=coreSplit3380 (shapeIdx3380 A s)
  have h:=encodeCoreBlockBound3372 A P q (shapeLoc3380 A P s)
    (coreBlocks3356.take (shapeIdx3380 A s).val) post _ hpost (shapeBound3380 A P q s hs.1)
  rw [(coreTagTable3372 (shapeIdx3380 A s)).2] at h
  rw [hs.2]
  exact h

include P in
theorem stBound (ρ:A.Env)(s:Fin 3)(i:Fin 27)(slot:Nat)
    (h:validShape3380 A P (ρ 8) (.old s i slot (ρ 7))):
    ltP A (teval E ρ (st s.val i.val (slotRad3364 i.val) slot)) (Q (ρ 8)):=by
  apply shapeAddressBound A P _ _ (.old s i slot (ρ 7))
  refine ⟨h,?_⟩
  rw [stExact3380 A P]
  change _=A.add (affineI3356 A P (predictedOff3372 (27*s.val+i.val)) (ρ 8)) _
  rw [oldIdxOff3380]
  rfl

include P in
theorem termBound (ρ:A.Env)(sign:Nat)(hs:sign<2):
    leP A (teval E ρ (termSign sign)) (A.succ (Q (ρ 8))):=by
  unfold termSign
  rw [affineTExact3356 A P]
  change leP A (affineI3356 A P (1018433,72+sign) (ρ 8)) _
  rw [affineConst3380 A P (ρ 8) (1018433,72) sign]
  have he:A.add (Q (ρ 8)) (num M 1)=A.succ (Q (ρ 8)):=by rw [numSucc2973 A P 0,(C).addS,show num M 0=A.zero by rfl,(C).add0]
  interval_cases sign
  · change leP A (A.add (Q (ρ 8)) A.zero) _
    rw [(C).add0]
    exact lt_le A _ _ ((lt_succ_le A C _ _).mpr (le_refl A C _))
  · rw [he]
    exact le_refl A C _

include P in
theorem arrBound (ρ:A.Env)(m:Fin 2)
    (h:ltP A (ρ 7) (affineI3356 A P (1,2) (ρ 8))):
    ltP A (teval E ρ (arrT (2*m.val) pT)) (Q (ρ 8)):=by
  apply shapeAddressBound A P _ _ (.arrive m (ρ 7))
  refine ⟨h,?_⟩
  rw [arrivalOffsetExact3380 A P]
  have hm:=m.isLt
  have he:predictedOff3372 (81+m.val)=(1018431+(2*m.val)/2,54+2*((2*m.val)/2)):=by
    have h0:¬81+m.val<81:=by omega
    have h1:81+m.val<83:=by omega
    simp [predictedOff3372,h0,h1]
  change _=A.add (affineI3356 A P (predictedOff3372 (81+m.val)) (ρ 8)) (ρ 7)
  rw [he]

include P in
theorem clearBound (ρ:A.Env)(i:Fin 2)(s:Fin 3)(g:Fin 2):
    ltP A (teval E ρ (clearT i.val s.val g.val)) (Q (ρ 8)):=by
  apply shapeAddressBound A P _ _ (.clean i s g)
  refine ⟨trivial,?_⟩
  rw [clearOffsetExact3380 A P]
  have he:predictedOff3372 (83+i.val)=(1018433,58+6*i.val):=by
    have hi:=i.isLt
    have h:i.val=0∨i.val=1:=by omega
    rcases h with h|h <;> rw [h] <;> rfl
  change _=A.add (affineI3356 A P (predictedOff3372 (83+i.val)) (ρ 8)) (num M (2*s.val+g.val))
  rw [he]

include P in
theorem qrewBound (ρ:A.Env)(g:Fin 2):
    ltP A (teval E ρ (qrewT g.val)) (Q (ρ 8)):=by
  apply shapeAddressBound A P _ _ (.qrew g)
  refine ⟨trivial,?_⟩
  rw [qrewOffsetExact3380 A P]
  rfl

#print axioms clearBound
#print axioms qrewBound
#print axioms shapeAddressBound
#print axioms stBound
#print axioms termBound
#print axioms arrBound
end ATG.PAResearch.A3385
