import DestDecode3229
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
def patchParams3237(base width target W:A.α)(ρ:A.Env):A.Env:=
  Arithmetic.push base (Arithmetic.push width (Arithmetic.push target (Arithmetic.push W ρ)))
def patchMap3237:TS
  | 0=>.var 0 | 1=>.var 1 | k+2=>.var (k+6)
def patchAddrT3237:PATerm:=.add (.add (.var 2) (.mul (.var 1) (.var 3))) (.var 0)
def patchRowD3237(g:DFormula):DFormula:=
  dor (dand (.eq (.var 1) (.var 4)) (substF patchMap3237 g))
      (dand (.neg (.eq (.var 1) (.var 4))) (bitD (.var 5) patchAddrT3237))
def patchHeaderD3237:DFormula:=bitD (.var 4) (.var 0)
include P in
theorem patchRuleExact3237(g:DFormula)(base width target W i off:A.α)(ρ:A.Env):
    feval E (Arithmetic.push off (Arithmetic.push i (patchParams3237 A base width target W ρ))) (patchRowD3237 g)↔
      (i=target∧feval E (Arithmetic.push off (Arithmetic.push i ρ)) g)∨
      (i≠target∧(M).bit (rowAddr2965 A base width i off) W):=by
  unfold patchRowD3237
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.substF_eval,bitD_internal E H Q]
  have he:Arithmetic.envT E (Arithmetic.push off (Arithmetic.push i (patchParams3237 A base width target W ρ))) patchMap3237=
      Arithmetic.push off (Arithmetic.push i ρ):=by
    funext j;rcases j with _|_|j<;>rfl
  rw [he]
  rfl
include P in
theorem patchHeaderExact3237(base width target W a:A.α)(ρ:A.Env):
    feval E (Arithmetic.push a (patchParams3237 A base width target W ρ)) patchHeaderD3237↔(M).bit a W:=by
  unfold patchHeaderD3237
  rw [bitD_internal E H Q]
  rfl

-- Complete arbitrary physical packed grid replacement at one internal row,
-- copying actual rank/header and every other physical row exactly.
include P in
theorem patchWholeRow3237(g:DFormula)(base width count target W:A.α)(ρ:A.Env):
    ∃V,(M).length V=A.succ (A.add base (A.mul count width))∧
      (∀a,ltP A a base→((M).bit a V↔(M).bit a W))∧
      (∀i off,ltP A i count→ ltP A off width→
        ((M).bit (rowAddr2965 A base width i off) V↔
          ((i=target∧feval E (Arithmetic.push off (Arithmetic.push i ρ)) g)∨
          (i≠target∧(M).bit (rowAddr2965 A base width i off) W)))):=by
  classical
  obtain ⟨V,hV,hh,hr⟩:=markedRowGrid2965 A P (patchRowD3237 g) patchHeaderD3237 base count width
    (patchParams3237 A base width target W ρ)
  refine ⟨V,hV,fun a ha=>(hh a ha).trans (patchHeaderExact3237 A P base width target W a ρ),?_⟩
  intro i off hi hoff
  exact (hr i off hi hoff).trans (patchRuleExact3237 A P g base width target W i off ρ)
#print axioms patchRuleExact3237
#print axioms patchHeaderExact3237
#print axioms patchWholeRow3237
end ATG.PAResearch.L3237
