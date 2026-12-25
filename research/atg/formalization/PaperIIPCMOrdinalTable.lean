import PaperIIPCMOrdinalFull
import PaperIIPCMTablesNativeFull
namespace ATG.PaperII.PCMOrdinalTable
open PaperI.Native PCMKernelClosure PCMEnum

/-- Actual prefix of the literal learner's ordinal enumeration, encoded
as the genuine mark-preserving ConePack list. This is a concrete input
to the eventual supplied event validator, not a list of accepted events
and not an oracle for any event predicate. -/
theorem candidates_rep : WRep (fun w=>ConePack.encode ((List.range (w.length+1)).map wordAt)) := by
  have h:=PCMTablesNativeFull.table _ PCMOrdinalFull.wordAt_rep
  have he:PCMKernelClosure.tabulate (fun w=>wordAt w.length)=
      (fun w=>ConePack.encode ((List.range (w.length+1)).map wordAt)):=by
    funext w
    unfold PCMKernelClosure.tabulate
    congr 1
    apply List.map_congr_left
    intro i hi
    simp
  rw [he] at h
  exact h

theorem candidate_at (w : Word) (i : Nat) (hi:i≤w.length) :
    ((ConePack.decode (ConePack.encode ((List.range (w.length+1)).map wordAt))).getD [])[i]?=some (wordAt i) := by
  simp [ConePack.decode_complete,List.getElem?_map,List.getElem?_range (by omega : i<w.length+1)]

#print axioms candidates_rep
#print axioms candidate_at
end ATG.PaperII.PCMOrdinalTable
