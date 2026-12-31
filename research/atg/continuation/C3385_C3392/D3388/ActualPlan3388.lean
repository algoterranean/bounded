import GlobalPlan3388
namespace ATG.PAResearch.D3388
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

include P in
theorem actualMember3388(η:A.Env):
    feval E η literalCoreRow3364↔RowCases3388 A P η:=
  literalMembers3380 A P η

-- Application to the exact generated original literal core relation:
-- unique total seven output fields, no assumed row oracle.
include P in
theorem actualGlobalPlan3388(ρ:A.Env)(w v:Nat)
    (hw:w<3)(hv:v<3)(hwv:ρ 12=num M w)(hvv:ρ 13=num M v)
    (hq:ltP A A.zero (ρ 7))(hsrc:SourceValid3388 A P ρ)
    (hx:ltP A (ρ 11) (affineI3356 A P (1018433,72) (ρ 7))):
    Planned3372 A P ρ coreRowD3364:=by
  change Planned3372 A P ρ (closeFormula3364 literalCoreRow3364)
  exact literalGlobalPlan3388 A P ρ literalCoreRow3364 w v (actualMember3388 A P) hw hv hwv hvv hq hsrc hx

#print axioms actualMember3388
#print axioms actualGlobalPlan3388
end ATG.PAResearch.D3388
