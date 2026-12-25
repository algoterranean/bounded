import PaperIISourceVirtualInput
/-! Whole actual search trajectory on a supplied read-only virtual input,
while physical external input is arbitrary and unchanged. Existing
two-work source/output chronology exactly preserved in five virtual
sectors. These sectors may be physically packed using the verified
one-work simulator; no claim yet that the generator output has been
moved to the initial virtual input sectors. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceVirtualWhole
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer
open ATG.PaperII.SourceVirtualInput
open ATG.PaperII.SourceSerialPhase (iter_eq)
open ATG.PaperII.PCMSearchBuffer (srun buffer)
open ATG.PaperII.PCMClockSplice (Good read_good)
abbrev Bits := PaperI.Native.Bits

def run (P:Search) (F G:Bits) (L ext t:Nat) : Config :=
  iterate (step .decision (some (ATG.PaperII.PCMDecisionFull.code (spec P))) G)
    (lift L F ext (initial .search (some (ATG.PaperII.PCMSearchTwin.code P)) L)) t

theorem source_inv (P:Search) (F:Bits) (L t:Nat) :
    Inv .search (some (ATG.PaperII.PCMSearchTwin.code P)) F L t (srun P F L t) := by
  unfold srun
  rw [iter_eq]
  exact iterate_inv .search _ _ _ _ (serialize_exact .search _ (ATG.PaperII.PCMSearchTwin.code_legal P))

theorem exact_run (P:Search) (F G:Bits) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t≤L) :
    run P F G L ext t=lift L F ext (srun P F L t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    obtain ⟨s,h,k,l,A,B,out,hcfg,hbuf,hlen,hA,hB⟩:=ATG.PaperII.PCMSearchBuffer.exact_buffer P F L t (by omega)
    have hin: (srun P F L t).inputHead≤F.length+1:=(source_inv P F L t).2.1
    rw [hcfg] at hin
    change h≤F.length+1 at hin
    change step .decision (some (ATG.PaperII.PCMDecisionFull.code (spec P))) G (run P F G L ext t)=
      lift L F ext (step .search (some (ATG.PaperII.PCMSearchTwin.code P)) F (srun P F L t))
    rw [ih (by omega),hcfg]
    by_cases hs:s<P.q
    · exact virtual_step P F G L ext s h k l A B out hs he hin hL (read_good _ _ hA) (read_good _ _ hB) (by omega)
    · have hF: (ATG.PaperII.PCMSearchTwin.code P).q≤(ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out).state:=Nat.le_of_not_gt hs
      have hG: (ATG.PaperII.PCMDecisionFull.code (spec P)).q≤(lift L F ext (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out)).state:=Nat.le_of_not_gt hs
      rw [terminal_frozen hF,terminal_frozen hG]

theorem exact_output (P:Search) (F G:Bits) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t≤L) :
    let c:=run P F G L ext t
    let v:=srun P F L t
    c.state=v.state ∧ c.inputHead=ext ∧
      c.workHeads.getD 2 0=v.inputHead ∧ c.workHeads.getD 3 0=v.inputHead ∧
      c.workHeads.getD 4 0=v.output.length ∧
      c.workCells.getD 2 []=inputTape L F ∧ c.workCells.getD 3 []=originTape L ∧
      c.workCells.getD 4 []=buffer L v.output := by
  rw [exact_run P F G L ext t hL he ht]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms source_inv
#print axioms exact_run
#print axioms exact_output
end ATG.PaperII.SourceVirtualWhole
