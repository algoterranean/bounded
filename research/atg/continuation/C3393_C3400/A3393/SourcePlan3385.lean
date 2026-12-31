import WrapCompose3385
import ActualPlan3388
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3388 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3353 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem planFromSource (q b e r:A.α)
    (hq:ltP A A.zero q)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else r) (staticFormula .decision)):
    ∀x w v,ltP A x (coreCnt A P q)→ltP A w (num M 3)→ltP A v (num M 3)→
      Planned3372 A P (corePlanEnv A (wrapParams A P q b e r) x w v) coreRowD3364:=by
  intro x w v hx hw hv
  rw [numSucc2973 A P 2] at hw hv
  obtain ⟨wi,hwi,hew⟩:=finiteIndex2973 A P w 2 ((lt_succ_le A C _ _).mp hw)
  obtain ⟨vi,hvi,hev⟩:=finiteIndex2973 A P v 2 ((lt_succ_le A C _ _).mp hv)
  let ρ:=corePlanEnv A (wrapParams A P q b e r) x w v
  have hsrc:SourceValid3388 A P ρ:=hs
  exact actualGlobalPlan3388 A P ρ wi vi (by omega) (by omega) hew hev hq hsrc hx

#print axioms planFromSource
end ATG.PAResearch.A3385
