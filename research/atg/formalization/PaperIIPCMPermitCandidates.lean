import PaperIIPCMPermitAssembly
import PaperIIPCMEventAnswer
import PaperIIPCMPermitTableFull

/-! All finite looping and permit assembly have been reduced to two
one-candidate literal gates. No additional assumption about native
bounded iteration, event selection, or PCM permit is used. -/
namespace ATG.PaperII.PCMPermitCandidates
open PaperI.Native PCMKernelClosure PCMPermitEventAlgebra
open PCMPermitAssembly PCMEventDiscovery PCMEventAnswer

theorem source_of_candidates (r:Nat)
    (hc:BRep (conflictCandidate r)) (hn:WRep (numericCandidate r)):EventSource r :=
  ⟨discover_rep_of_candidate PCMPermitTableFull.table r hc,
   answer_rep_of_candidate PCMPermitTableFull.table r hn⟩

theorem permit_of_candidates (r:Nat)
    (hc:BRep (conflictCandidate r)) (hn:WRep (numericCandidate r)):BRep (permitKernel r) :=
  permit_rep_of_events PCMPermitTableFull.table r (source_of_candidates r hc hn)

#print axioms source_of_candidates
#print axioms permit_of_candidates
end ATG.PaperII.PCMPermitCandidates
