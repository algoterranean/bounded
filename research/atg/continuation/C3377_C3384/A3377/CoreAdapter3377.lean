import WrapAll3377
import ActionsLegal3372
namespace ATG.PAResearch.A3377
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def asRow (o:Outputs3372 A.α):RowVals A:=⟨o.d,o.w0,o.w1,o.im,o.m0,o.m1,o.out⟩
def asOut (o:RowVals A):Outputs3372 A.α:=⟨o.d,o.w0,o.w1,o.im,o.m0,o.m1,o.out⟩

theorem rowOutInv (o:RowVals A):asRow A (asOut A o)=o:=by cases o;rfl
theorem outRowInv (o:Outputs3372 A.α):asOut A (asRow A o)=o:=by cases o;rfl

-- Actual D3372 environment: output placeholders plus exact core tail.
def corePlanEnv (ρ:A.Env)(x w v:A.α):A.Env
 | 0=>A.zero
 | 1=>A.zero
 | 2=>A.zero
 | 3=>A.zero
 | 4=>A.zero
 | 5=>A.zero
 | 6=>A.zero
 | n+7=>coreTail A ρ x w v n

theorem corePlanEnvExact (ρ:A.Env)(x w v:A.α)(o:Outputs3372 A.α):
    setOut3372 A (corePlanEnv A ρ x w v) o=
      valsEnv A (asRow A o) (coreTail A ρ x w v):=by
  funext i;rcases i with _|_|_|_|_|_|_|i <;> rfl

include P in
theorem corePlanRel (ρ:A.Env)(x w v:A.α)(o:Outputs3372 A.α):
    feval E (setOut3372 A (corePlanEnv A ρ x w v) o) coreRowD3364↔
      CoreRel A P ρ x w v (asRow A o):=by
  unfold CoreRel
  rw [corePlanEnvExact A]

-- This consumes the original D3372 Planned/ActionsLegal interface
-- on the ACTUAL globally closed coreRowD formula, not decoded-local
-- phase uniqueness. Destination bound remains an explicit hypothesis.
include P in
theorem readyOfPlans (ρ:A.Env)
    (h:∀x w v,ltP A x (coreCnt A P (ρ 2))→ltP A w (num M 3)→ltP A v (num M 3)→
      Planned3372 A P (corePlanEnv A ρ x w v) coreRowD3364 ∧
      ActionsLegal3372 A P (corePlanEnv A ρ x w v) coreRowD3364 ∧
      (∀o:Outputs3372 A.α,feval E (setOut3372 A (corePlanEnv A ρ x w v) o) coreRowD3364→
         leP A o.d (A.succ (coreCnt A P (ρ 2))))) :
    CoreReady A P ρ:=by
  intro x w v hx hw hv
  obtain ⟨⟨o,ho⟩,ha,hd⟩:=h x w v hx hw hv
  have hEval:= (ho o).mpr rfl
  obtain ⟨hw0,hw1,him,hm0,hm1,hout⟩:=ha o hEval
  refine ⟨asRow A o,(corePlanRel A P ρ x w v o).mp hEval,hd o hEval,?_,hout,?_⟩
  · intro i hi
    interval_cases i
    · exact hw0
    · exact hw1
    · change leP A o.im (num M 2)
      rw [him];exact numMono2965 A P 1 2 (by decide)
    · exact hm0
    · exact hm1
    · change leP A o.out (num M 2)
      rw [hout];exact numMono2965 A P 0 2 (by decide)
  · intro u hu
    have he:CoreRel A P ρ x w v (asRow A (asOut A u)):=by rw [rowOutInv A];exact hu
    have he':= (ho (asOut A u)).mp ((corePlanRel A P ρ x w v (asOut A u)).mpr he)
    exact (rowOutInv A u).symm.trans (congrArg (asRow A) he')

#print axioms rowOutInv
#print axioms outRowInv
#print axioms corePlanEnvExact
#print axioms corePlanRel
#print axioms readyOfPlans
end ATG.PAResearch.A3377
