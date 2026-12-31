import StageBody3221
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3205
open ATG.TwoSorted PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.NativeSATCode
open Arithmetic (feval push)
set_option maxHeartbeats 1200000
attribute [local irreducible] stageBody3213 unaryD3213
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "B" => expanded_beta A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C
local notation "codeW" => embedWord2973 A nativeWord

-- ∀ stage length N ∃ d,u ∀F,w, actual typed Q on legal F.
-- e externally supplied (one distinguished fixed code is enough).
def fixedChoiceMap3213:TS:=fun i=>if i=0 then .var 0 else .var 1
def fixedWindowD3213:DFormula:=
  .all (.ex (.ex (dand (substF fixedChoiceMap3213 unaryD3213)
    (dand (dle (.succ .zero) (.var 1)) (.all (.all stageBody3213))))))
include P in
theorem fixedWindowExact3213(e:A.α):
    feval E (fun _=>e) fixedWindowD3213↔
    ∀N,∃d u,MarkedUnary2941 A P d u∧leP A (oneA A) d∧
      ∀F w,legal2933 A P F∧leP A ((M).length F) N→PhysicalQ2941 A P e F d u w:=by
  change (∀N,∃d u,feval E (Arithmetic.push u (Arithmetic.push d (Arithmetic.push N (fun _=>e))))
    (dand _ _))↔_
  apply forall_congr';intro N
  apply exists_congr;intro d
  apply exists_congr;intro u
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.dle_eval E H]
  have he:Arithmetic.envT E (Arithmetic.push u (Arithmetic.push d (Arithmetic.push N (fun _=>e))))
      fixedChoiceMap3213=Arithmetic.push u (fun _=>d):=by funext i;cases i<;>rfl
  rw [he]
  apply and_congr (unaryExact3213 A P u d)
  apply and_congr Iff.rfl
  change (∀F w,feval E (Arithmetic.push w (Arithmetic.push F (Arithmetic.push u
    (Arithmetic.push d (Arithmetic.push N (fun _=>e)))))) stageBody3213)↔_
  apply forall_congr';intro F
  apply forall_congr';intro w
  have hs:Arithmetic.push w (Arithmetic.push F (Arithmetic.push u
    (Arithmetic.push d (Arithmetic.push N (fun _=>e)))))=stageEnv3213 A w F u d N e:=by
    funext i;rcases i with _|_|_|_|_|i<;>rfl
  rw [hs]
  exact stageBodyExact3213 A P w F u d N e
include P in
theorem fixedWindowTrue3213:feval E (fun _=>codeW) fixedWindowD3213:=by
  apply (fixedWindowExact3213 A P codeW).mpr
  intro N
  obtain ⟨d,u,hu,hd,h⟩:=actualPhysicalQWindow3213 A P N
  exact ⟨d,u,hu,hd,fun F w hh=>h F hh.2 hh.1 w⟩

#print axioms fixedWindowExact3213
#print axioms fixedWindowTrue3213
end ATG.PAResearch.L3213
