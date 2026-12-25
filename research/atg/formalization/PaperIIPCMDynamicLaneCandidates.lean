import PaperIIPCMDynamicLaneNumeric

/-! One genuine dynamic-ordinal conflict checker. Each projected
predicate has its own native implementation theorem; only the final
finite Boolean conjunction is assembled here. All original decoded
event/certificate validity conditions remain literal. -/
namespace ATG.PaperII.PCMDynamicLaneCandidates
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordTapeStep PCMRecordHeadStep
open PCMRecordCompose PCMConflictCandidate PCMConflictVerifier PCMEventFrontCore PCMEventDiscovery
open PCMNativeComplete
set_option maxHeartbeats 800000

def conflictSyntaxProjected : Word→Bool :=
  onOldBool (fun w=>eventSyntax (nth 2 w))
theorem conflictSyntaxProjected_rep : BRep conflictSyntaxProjected := by
  have h:BRep (fun w=>eventSyntax (nth 2 w)) :=
    PCMBooleanComp.boolComp eventSyntax (nth 2) eventSyntax_rep (nth_rep 2)
  exact onOldBool_rep (fun w=>eventSyntax (nth 2 w)) h

def conflictVerifierProjected : Word→Bool :=
  onOldBool (fun w=>verifyConflictWord (eventConflictWord w))
theorem conflictVerifierProjected_rep (K:CertificateKernels) : BRep conflictVerifierProjected := by
  have hv:BRep verifyConflictWord:=verifyConflictWord_rep K
  have hh:BRep (fun w=>verifyConflictWord (eventConflictWord w)):=
    PCMBooleanComp.boolComp verifyConflictWord eventConflictWord hv eventConflictWord_rep
  exact onOldBool_rep (fun w=>verifyConflictWord (eventConflictWord w)) hh

def conflictOrdinalProjected : Word→Bool :=lengthW (onOld (ofConflict 0)) left
theorem conflictOrdinalProjected_rep:BRep conflictOrdinalProjected:=
  lengthW_rep (onOld (ofConflict 0)) left (onOld_rep (ofConflict 0) (ofConflict_rep 0)) PCMLeft.left_rep

def conflictIndexProjected : Word→Bool :=onOldBool (lengthW (ofConflict 1) (nth 0))
theorem conflictIndexProjected_rep:BRep conflictIndexProjected:=
  onOldBool_rep (lengthW (ofConflict 1) (nth 0))
    (lengthW_rep (ofConflict 1) (nth 0) (ofConflict_rep 1) (nth_rep 0))

def conflictSizeProjected : Word→Bool :=onOldBool (lengthW (ofConflict 2) (nth 1))
theorem conflictSizeProjected_rep:BRep conflictSizeProjected:=
  onOldBool_rep (lengthW (ofConflict 2) (nth 1))
    (lengthW_rep (ofConflict 2) (nth 1) (ofConflict_rep 2) (nth_rep 1))

def conflictGate : Word→Bool :=
  allChecks [conflictSyntaxProjected,conflictVerifierProjected,conflictOrdinalProjected,
    conflictIndexProjected,conflictSizeProjected]

theorem conflictGate_rep (K:CertificateKernels):BRep conflictGate:=by
  unfold conflictGate
  apply allChecks_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact conflictSyntaxProjected_rep
  · exact conflictVerifierProjected_rep K
  · exact conflictOrdinalProjected_rep
  · exact conflictIndexProjected_rep
  · exact conflictSizeProjected_rep

theorem conflictGate_exact (w:Word):
    conflictGate w=conflictCandidate (left w).length (right w) := by
  rw [←candidateCheck_exact]
  simp only [conflictGate,allChecks,List.all_cons,List.all_nil,Bool.and_true,
    conflictSyntaxProjected,conflictVerifierProjected,conflictOrdinalProjected,
    conflictIndexProjected,conflictSizeProjected,onOldBool,dyn_length,candidateCheck,Bool.and_assoc]

theorem dynamicConflict:BRep (fun w=>conflictCandidate (left w).length (right w)):=by
  rw [←funext conflictGate_exact]
  exact conflictGate_rep certificates

#print axioms conflictSyntaxProjected_rep
#print axioms conflictVerifierProjected_rep
#print axioms conflictOrdinalProjected_rep
#print axioms conflictIndexProjected_rep
#print axioms conflictSizeProjected_rep
#print axioms conflictGate_rep
#print axioms conflictGate_exact
#print axioms dynamicConflict
end ATG.PaperII.PCMDynamicLaneCandidates
