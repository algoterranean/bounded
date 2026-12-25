import PaperIIPCMVerifyFull
import PaperIIPCMPairFull
import PaperIIPCMRunSearchFull
import PaperIIPCMMarker
namespace PaperI.RawSearchDecisionCompiler
open ATG.PaperII PaperI.Native
open PCMKernelClosure PCMClocked PCMEnum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
def checkSearch (r : Routine) (F : Word) : Bool :=
  RawParser.verify (mark F) (mark (searchRaw r F))

theorem checkSearch_rep (r : Routine) : BRep (checkSearch r) := by
  have hm:=PCMWordCompFull.wordComp mark (searchRaw r) PCMMarker.marker_rep (PCMRunSearchFull.runSearch r)
  have hp:=PCMPairFull.pair mark (fun F=>mark (searchRaw r F)) PCMMarker.marker_rep hm
  have h:=PCMBooleanComp.boolComp verifyPair (fun F=>pairRaw (mark F) (mark (searchRaw r F))) PCMVerifyFull.verify hp
  have he : (fun F=>verifyPair (pairRaw (mark F) (mark (searchRaw r F))))=checkSearch r := by
    funext F
    simp [verifyPair,left_pair,right_pair,checkSearch]
  rw [he] at h
  exact h

theorem checkSearch_decides (r : Routine)
    (hs:∀ F:Word,(∃ a:Word,RawParser.verify (mark F) (mark a)=true)→checkSearch r F=true) (F : Word) :
    checkSearch r F=true↔∃ a:Word,RawParser.verify (mark F) (mark a)=true := by
  constructor
  · intro h
    exact ⟨searchRaw r F,h⟩
  · exact hs F

#print axioms checkSearch_rep
#print axioms checkSearch_decides
end
end PaperI.RawSearchDecisionCompiler
