import CoreCert3436
import ActualPlan3388
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.D3388 ATG.PAResearch.L3229
open ATG.PAResearch.A3369 ATG.PAResearch.A3377
open Arithmetic (feval teval)
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

noncomputable def coreEnv3444(ρ:A.Env)(x:A.α)(w v:Nat)(c:RowVals A):A.Env:=
  valsEnv A c (coreTail A ρ x (num M w) (num M v))

-- The closed physical row is equivalent to its exact selected finite
-- phase with arbitrary internal provenance. Use the sealed generic
-- theorem rather than unfold the giant literal disjunction.
include P in
theorem coreSelected3444(ρ:A.Env)(x:A.α)(w v:Nat)(c:RowVals A)(hw:w<3)(hv:v<3):
    CoreRel A P ρ x (num M w) (num M v) c↔Selected3388 A P (coreEnv3444 A P ρ x w v c) w v:=
  selectClosed3388 A P (coreEnv3444 A P ρ x w v c) literalCoreRow3364 w v
    (actualMember3388 A P) hw hv rfl rfl

include P in
theorem coreCase3444(ρ:A.Env)(x:A.α)(w v:Nat)(c:RowVals A)(s:Shape3380 A.α)(z:A.α)
    (hw:w<3)(hv:v<3)
    (hs:shapeAt3380 A P (ρ 2) x s)
    (hz:destNeeded3380 A P (coreEnv3444 A P ρ x w v c) s v z)
    (hb:feval E (openEnv3380 A (coreEnv3444 A P ρ x w v c) (paramOf3380 A s) z) (bodyFor3380 A s w v)):
    CoreRel A P ρ x (num M w) (num M v) c:=
  (coreSelected3444 A P ρ x w v c hw hv).mpr ⟨s,z,hs,hz,hb⟩

#print axioms coreSelected3444
#print axioms coreCase3444
end ATG.PAResearch.D3444
