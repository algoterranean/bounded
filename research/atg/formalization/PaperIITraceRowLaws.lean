import PaperIITraceChronology
/-! Discharge the chronology's entire physical row law for both literal
machine kinds using their exact source trajectory, not an assumption. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 2000
namespace ATG.PaperII.TraceRowLaws
open PaperI.Native PCMSearchTwin TraceDispatch TracePlan
open PCMFiveSector (Packed offset)
open PCMClockSplice (Good tape_good)
open PCMRight (tape)
open PCMSearchPhase (cfg2)
open PCMSimulatedPrefix (srcRun H D)
open ProducerTraceLayout (rowBits)
open PCMCutoff (iter)
open PCMSearchBuffer (srun lift)

def decisionPayload (P:PCMDecisionFull.Spec) (X:Word) (L j:Nat):Word:=
  rowBits (encodeWire .decision P.q X.length L (srcRun P X L j))
def searchPayload (P:Spec) (X:Word) (L j:Nat):Word:=
  rowBits (encodeWire .search P.q X.length L (srun P X L j))

theorem decision_rowLaw (P:PCMDecisionFull.Spec) (d:Nat) (X:Word) (T L:Nat):
    let p:=plan .decision P d
    ∀ j≤L,∀ A:List Nat,∀ out:Word,
      Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j))→
      TraceInputHead.Scratch A (offset 0 L 5) (X.length+1)→
      ∃ u≤P.q+2*X.length+65*L+182,
      iter (step .search (some (code (TraceDispatch.spec p))) X)
        (cfg2 p.M T (start p (srcRun p.P X L j).state) (srcRun p.P X L j).inputHead 0 (j+1) A (tape T L) out) u=
        cfg2 p.M T (start p (srcRun p.P X L j).state+p.W) (srcRun p.P X L j).inputHead
          0 (j+1) A (tape T L) (out++decisionPayload P X L j) := by
  intro p j hj A out pack scratch
  let c:=srcRun P X L j
  obtain ⟨s,x,k,l,m,n,z,U,V,W,C,E,hc,hstate,hinput,hk,hl,hm,hn,hz,hU,hV,hW,hC,hE,gU,gV,gW,gC,gE⟩:=
    PCMSimulatedPrefix.shape P X L j
  have hc':c=PCMDecisionFull.cfg s x k l m n z U V W C E:=hc
  have hs:c.state<P.q+2:=by rw [hc'];change s<P.q+2;omega
  have hh:c.inputHead≤X.length+1:=by rw [hc'];exact hinput
  have hheads:c.workHeads.length=5:=by rw [hc'];rfl
  have hcells:c.workCells.length=5:=by rw [hc'];rfl
  have hL:∀ xs∈c.workCells,xs.length=L+1:=by
    intro xs hxs
    rw [hc'] at hxs
    change xs∈[U,V,W,C,E] at hxs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxs
    rcases hxs with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact TracePlanRows.decisionRow P d X T L (j+1) A (tape T L) c out hs hh (tape_good _ _) pack scratch hheads hcells hL

#print axioms decision_rowLaw
end ATG.PaperII.TraceRowLaws
