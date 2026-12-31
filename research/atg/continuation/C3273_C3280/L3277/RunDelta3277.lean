import RunGraph3277
namespace ATG.PAResearch.L3277
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2621
open Arithmetic (feval push)
set_option maxHeartbeats 7000000

def runSigma3277:Sigma runGraph3277:=
  sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_subst _ (sigma_terminalScan true)) (sigma_subst _ (sigma_terminalScan false)))
    (sbEq _ _)))

def otherRunMap3277:TS
  | 0=>.var 0 | 1=>.var 2 | 2=>.var 3 | _=>.var 4
def otherRunD3277:DFormula:=
  .ex (dand (.neg (.eq (.var 0) (.var 1))) (substF otherRunMap3277 runGraph3277))
def otherRunSigma3277:Sigma otherRunD3277:=
  sigma_ex (sigma_and (sigma_of_bounded (.neg (.eq _ _))) (sigma_subst _ runSigma3277))

theorem otherRunExact3277(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ otherRunD3277↔¬feval A ρ runGraph3277:=by
  classical
  rw [runGraphLocal3277 A P ρ]
  unfold otherRunD3277
  change (∃o,feval A (push o ρ) (dand _ _))↔_
  have hmap(o:A.α):Arithmetic.envT A (push o ρ) otherRunMap3277=runEnv3277 A o (ρ 1) (ρ 2) (ρ 3):=by
    funext j;rcases j with _|_|_|j<;>rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hmap]
  change (∃o,o≠ρ 0∧feval A (runEnv3277 A o (ρ 1) (ρ 2) (ρ 3)) runGraph3277)↔_
  obtain ⟨o,ho,huniq⟩:=runGraphTotalUnique3277 A P (ρ 1) (ρ 2) (ρ 3)
  constructor
  · rintro ⟨x,hne,hx⟩ hbad
    exact hne ((huniq x hx).trans (huniq _ hbad).symm)
  · intro h
    exact ⟨o,fun he=>h (he ▸ ho),ho⟩

def runDelta3277:Delta runGraph3277:=
  ⟨runSigma3277,sigma_equiv otherRunSigma3277 (fun A P ρ=>(otherRunExact3277 A P ρ).symm)⟩

theorem actualRunSigma3277(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ runGraph3277↔∃w,feval A (Arithmetic.push w ρ) runDelta3277.yes.matrix:=
  runDelta3277.yes.exact A P ρ

theorem actualRunComplementSigma3277(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    ¬feval A ρ runGraph3277↔∃w,feval A (Arithmetic.push w ρ) runDelta3277.no.matrix:=
  runDelta3277.no.exact A P ρ

#print axioms runSigma3277
#print axioms otherRunExact3277
#print axioms runDelta3277
#print axioms actualRunSigma3277
#print axioms actualRunComplementSigma3277
end ATG.PAResearch.L3277
