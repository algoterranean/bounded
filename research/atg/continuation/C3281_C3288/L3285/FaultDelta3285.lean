import FaultKinds3285
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2621 ATG.PAResearch.L3277
open Arithmetic (feval)
set_option maxHeartbeats 4000000
def pinnedSatSigma3285(v:Bool):Sigma (pinnedSat3285 v):=sigma_subst _ sigma_satScan
def pinnedRunSigma3285(v:Bool):Sigma (pinnedRun3285 v):=sigma_subst _ runSigma3277
def signedCorrectSigma3285:Sigma signedCorrect3285:=
  sigma_or (sigma_and (pinnedRunSigma3285 true) (pinnedSatSigma3285 true))
      (sigma_and (pinnedRunSigma3285 false) (pinnedSatSigma3285 false))
def faultSigma3285:Sigma faultD3285:=
  sigma_or (sigma_subst _ runSigma3277)
    (sigma_or (sigma_and (pinnedRunSigma3285 true) (pinnedSatSigma3285 false))
       (sigma_and (pinnedRunSigma3285 false) (pinnedSatSigma3285 true)))

theorem faultWitness3285(A:Arithmetic.{0})(P:ModelsPA A)(e d F:A.α):
    ¬feval A (correctEnv3285 A e d F) signedCorrect3285↔
    ∃w,feval A (Arithmetic.push w (correctEnv3285 A e d F)) faultSigma3285.matrix:=
  (faultDExact3285 A P e d F).symm.trans (faultSigma3285.exact A P _)

theorem correctWitness3285(A:Arithmetic.{0})(P:ModelsPA A)(e d F:A.α):
    feval A (correctEnv3285 A e d F) signedCorrect3285↔
    ∃w,feval A (Arithmetic.push w (correctEnv3285 A e d F)) signedCorrectSigma3285.matrix:=
  signedCorrectSigma3285.exact A P _

#print axioms signedCorrectSigma3285
#print axioms faultSigma3285
#print axioms faultWitness3285
#print axioms correctWitness3285
end ATG.PAResearch.L3285
