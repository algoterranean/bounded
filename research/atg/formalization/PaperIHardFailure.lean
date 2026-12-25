import PaperIHardPathCNF

/-! Exact finite failure alternatives in the principal Paper I bridge.
A supplied genuine failing history on any positive input for the hard
code must be long and supplies an actual verifying path-CNF assignment. -/
namespace PaperI.HardNative
open PaperI.Native ATG.PaperII ATG.PaperII.RawParser
noncomputable section

/-- The semantic content of the terminal failure test on a supplied
checked native trace: actual final state and actual emitted word. -/
def failedAt (L : Layout) (F : Bits) (T : Nat) : Prop :=
  ¬((runAt L F T T).state=L.q ∧ verify (mark F) (mark (runAt L F T T).output)=true)

theorem supplied_final_failure (L : Layout) (F : Bits) (T : Nat) (cs : List Config)
    (hc : RowsSem .search (some (code L)) F T cs) :
    (¬((cs.getD T (initial .search (some (code L)) T)).state=L.q ∧
      verify (mark F) (mark (cs.getD T (initial .search (some (code L)) T)).output)=true)) ↔
    failedAt L F T := by
  unfold failedAt
  rw [supplied_rows_runAt L F T cs hc T le_rfl]

theorem hard_failure_extracts_path (t : Nat) (ht : 3≤t) (P : Nat→Nat→Nat)
    (hP : ∀ i<heightK t,∀ v<widthN t,P i v<widthN t)
    (F a W : Bits) (d : Nat) (hd : 2≤d) (ha : verify (mark F) (mark a)=true)
    (hc : checkPackedTrace .search (marked (hardLayout t P)) (mark F) ((F.length+2)^d) W=true)
    (hf : failedAt (hardLayout t P) F ((F.length+2)^d)) :
    let L:=hardLayout t P
    heightK t<F.length ∧ verify (encodeCNF (pathCNF L))
      (mark (extractedAssignment L F W ((F.length+2)^d)))=true := by
  let L:=hardLayout t P
  have H:=hardLayout_fits t ht P hP
  have hn : heightK t<F.length := by
    by_contra! hh
    exact hf (actual_hard_code_short t ht P hP F a ((F.length+2)^d) d hh ha hd)
  have hT : L.h+2+L.k≤(F.length+2)^d := by
    have hh:=long_clock_covers L F.length d hn hd (show L.k≤L.h+1 by
      change heightK t≤heightK t+1;omega)
    omega
  exact ⟨hn,extractedAssignment_verifies L H F W _ hc hn hT⟩

#print axioms supplied_final_failure
#print axioms hard_failure_extracts_path
end
end PaperI.HardNative
