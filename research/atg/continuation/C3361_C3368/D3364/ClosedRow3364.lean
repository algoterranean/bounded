import Dispatcher3364
namespace ATG.PAResearch.D3364
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "E" => expanded A (core_of_literal_PA A P)

-- Externally visible [d,wr0,wr1,inputMove,move0,move1,out,q,b,E,R,x,w,v].
-- Existentially bind literal decoded parameter p and source dest z.
def closedMap3364:TS:=fun i=>
  if i<7 then .var (i+2)
  else if i=7 then .var 1
  else if i<12 then .var (i+1)
  else if i=12 then .var 0
  else .var i
def closeFormula3364(f:DFormula):DFormula:=
  .ex (.ex (substF closedMap3364 f))
def coreRowD3364:DFormula:=closeFormula3364 literalCoreRow3364

include P in
theorem closeFormulaExact3364(ρ:A.Env)(f:DFormula):
    feval E ρ (closeFormula3364 f)↔
    ∃p z,feval E (Arithmetic.envT E (Arithmetic.push z (Arithmetic.push p ρ)) closedMap3364) f:=by
  unfold closeFormula3364
  change (∃p z,feval E (Arithmetic.push z (Arithmetic.push p ρ))
    (substF closedMap3364 f))↔_
  constructor
  · rintro ⟨p,z,h⟩
    exact ⟨p,z,(Arithmetic.substF_eval E f (Arithmetic.push z (Arithmetic.push p ρ)) closedMap3364).mp h⟩
  · rintro ⟨p,z,h⟩
    exact ⟨p,z,(Arithmetic.substF_eval E f (Arithmetic.push z (Arithmetic.push p ρ)) closedMap3364).mpr h⟩

#print axioms closeFormulaExact3364
end ATG.PAResearch.D3364
