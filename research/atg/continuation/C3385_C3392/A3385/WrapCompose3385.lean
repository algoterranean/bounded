import CoreAction3385
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3353 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
noncomputable def wrapParams (q b e r:A.α):A.Env
 | 0=>wrapQ A P q
 | 1=>(M).length (A.succ (wrapQ A P q))
 | 2=>q
 | 3=>b
 | 4=>e
 | 5=>r
 | _=>A.zero

include P in
theorem readyOfPlanBound (ρ:A.Env)
    (hp:∀x w v,ltP A x (coreCnt A P (ρ 2))→ltP A w (num M 3)→ltP A v (num M 3)→
      Planned3372 A P (corePlanEnv A ρ x w v) coreRowD3364)
    (hd:∀x w v,ltP A x (coreCnt A P (ρ 2))→ltP A w (num M 3)→ltP A v (num M 3)→
      ∀o:Outputs3372 A.α,feval E (setOut3372 A (corePlanEnv A ρ x w v) o) coreRowD3364→
      leP A o.d (A.succ (coreCnt A P (ρ 2)))):
    CoreReady A P ρ:=by
  apply readyOfPlans A P
  intro x w v hx hw hv
  exact ⟨hp x w v hx hw hv,actualCoreActions A P _,hd x w v hx hw hv⟩

include P in
theorem compileFromPlans (q b e r:A.α)
    (hp:∀x w v,ltP A x (coreCnt A P q)→ltP A w (num M 3)→ltP A v (num M 3)→
      Planned3372 A P (corePlanEnv A (wrapParams A P q b e r) x w v) coreRowD3364)
    (hd:∀x w v,ltP A x (coreCnt A P q)→ltP A w (num M 3)→ltP A v (num M 3)→
      ∀o:Outputs3372 A.α,feval E (setOut3372 A (corePlanEnv A (wrapParams A P q b e r) x w v) o) coreRowD3364→
      leP A o.d (A.succ (coreCnt A P q))):
    ∃b' R W,b'=(M).length (A.succ (wrapQ A P q))∧RankLocal3229 A P (wrapQ A P q) b' R∧
      Eval M (fun i=>if i=0 then wrapQ A P q else b') (fun i=>if i=0 then W else R) (staticFormula .search)∧
      (M).length W=A.succ (area A P (wrapQ A P q) b')∧
      (∀i j,ltP A i (cnt A P (wrapQ A P q))→ltP A j (stride A P b')→
       ((M).bit (addr A P (wrapQ A P q) b' i j) W↔feval E (Arithmetic.push j (Arithmetic.push i (wrapParams A P q b e r))) (rowBitD wrappedRowsD))):=by
  exact packedWrapped A P (wrapParams A P q b e r) rfl rfl
    (readyOfPlanBound A P (wrapParams A P q b e r) hp hd)

#print axioms readyOfPlanBound
#print axioms compileFromPlans
end ATG.PAResearch.A3385
