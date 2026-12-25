import PaperIIPCMParamInitContract
import PaperIIPCMParamFinishCore
import PaperIIPCMParamTailContract
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMParamTable
open PaperI.Native PCMKernelClosure PCMClocked PCMSearchTwin
open PCMParamFinishCore
open PCMClockSplice (Good)
open PCMSearchPhase (cfg2 run)
open PCMNativePhaseList (Phase offset width)
open PCMTablesCyclicLink (full fork tailStart)
open PCMTablesLoopFull (body grow spec)
open SourceVirtualReady (Ready)

theorem table (f:Word→Word) (hf:WRep f) : WRep (paramTable f) :=by
  obtain ⟨P,a,ha,hP⟩:=PCMPairTransforms.field_total f hf
  let d:=a+1
  let M:=PCMTwoClockWrapper.swap d
  let pre:=PCMParamInit.phases d
  let tail:=PCMParamTail.phases M
  let r:=routine (spec P M pre tail) (2*d+18)
  have hD:2≤d:=by dsimp[d];omega
  have hi:InitOK P M pre tail d:=PCMParamInitContract.initOK P d hD tail
  have ht:TailOK P M pre tail d:=PCMParamTailContract.tailOK P M pre d hD
  apply canonical_complete f r
  intro x u
  exact compile_valid f P a ha hP M pre tail hi ht x u

#print axioms table
end ATG.PaperII.PCMParamTable
