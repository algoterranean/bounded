import SourcePlan3385
import GlobalBound3393
namespace ATG.PAResearch.A3393
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3388 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3353 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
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
theorem compileSourceStatic (q b e r:A.α)
    (hq:ltP A A.zero q)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else r) (staticFormula .decision))
    (hstatic:∀ρ:A.Env,ltP A A.zero (ρ 8)→StaticDest A P ρ):
    ∃b' R W,b'=(M).length (A.succ (wrapQ A P q))∧RankLocal3229 A P (wrapQ A P q) b' R∧
      Eval M (fun i=>if i=0 then wrapQ A P q else b') (fun i=>if i=0 then W else R) (staticFormula .search)∧
      (M).length W=A.succ (area A P (wrapQ A P q) b')∧
      (∀i j,ltP A i (cnt A P (wrapQ A P q))→ltP A j (stride A P b')→
       ((M).bit (addr A P (wrapQ A P q) b' i j) W↔feval E (Arithmetic.push j (Arithmetic.push i (wrapParams A P q b e r))) (rowBitD wrappedRowsD))):=by
  apply compileFromPlans A P q b e r (planFromSource A P q b e r hq hs)
  intro x w v hx hw hv o ho
  let η:=setOut3372 A (corePlanEnv A (wrapParams A P q b e r) x w v) o
  have hds:∀p z,StaticDest A P (openEnv3380 A η p z):=by
    intro p z
    apply hstatic
    exact hq
  exact actualCoreDest A P η hds ho

#print axioms compileSourceStatic
end ATG.PAResearch.A3393
