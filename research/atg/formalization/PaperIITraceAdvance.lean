import PaperIITraceDispatchRun
import PaperIITracePlanRows
/-! Actual single source advancement in the now complete dispatcher.
The prior row bits are preserved, each genuine source row edit uses
the existing chronological source relation, and the scratch tail
survives. Early terminal rows do not execute any further source step. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceAdvance
open PaperI.Native PCMSearchTwin TraceDispatch TraceDispatchRun
open PCMSearchPhase (cfg2 lift)
open PCMFiveSector (Packed offset scanValue)
open PCMClockSplice (Good tape_good)
open PCMRight (tape)
open PCMSimulatedPrefix (srcRun H D)
open PCMSourceSimulator (readBase rowId rowBase sourceRow writes)
open PCMFiveWrites (heads vals editAll)
open PCMCutoff (iter iter_add)

theorem live_advance (p:Plan) (X:Word) (T L j:Nat) (A:List Nat) (out:Word)
    (hj:j<L) (hT:L<T)
    (pack:Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j)))
    (scratch:TraceInputHead.Scratch A (offset 0 L 5) (X.length+1))
    (hs:(srcRun p.P X L j).state<p.P.q):
    let c:=srcRun p.P X L j
    let c':=srcRun p.P X L (j+1)
    ∃ t B,t≤40*L+153 ∧
      iter (step .search (some (code (spec p))) X)
      (cfg2 p.M T (start p c.state+p.W) c.inputHead 0 (j+1) A (tape T L) out) t=
      cfg2 p.M T (start p c'.state) c'.inputHead 0 (j+2) B (tape T L) out ∧
      Packed B 0 L (H c') (D c') ∧ TraceInputHead.Scratch B (offset 0 L 5) (X.length+1) := by
  intro c c'
  have hh:c.inputHead≤X.length+1:=by
    obtain ⟨s,x,k,l,m,n,z,U,V,W,C,E,he,hstate,hinput,_⟩:=PCMSimulatedPrefix.shape p.P X L j
    rw [show c=PCMDecisionFull.cfg s x k l m n z U V W C E from he]
    exact hinput
  obtain ⟨he,hh',hHeads,hCells,moves⟩:=PCMSimulatedPrefix.source_relation p.P X L j hj hs
  let r:=rowId c.state (inputSymbol X c.inputHead) (scanValue (H c) (D c) 5)
  let W:=writes p.P r
  let B:=editAll W 0 L (H c) A 5
  have hr:r<972*p.P.q:=by
    have hc:=PCMFiveSector.scan_bound A 0 L (H c) (D c) pack 5 (by decide)
    have ha:=inputSymbol_bound X c.inputHead
    unfold r rowId
    change c.state<p.P.q at hs
    omega
  have gA:Good A:=(pack 0 (by decide)).good
  have hf:=fork_tick p X T L j c.state c.inputHead A out (by change c.state<p.P.q at hs;omega) gA hh (by omega) hT
  rw [if_neg (by omega : j≠L),if_pos hs] at hf
  obtain ⟨u,hu,hU,safe,pp⟩:=PCMPreCommit.first_commit p.P X T c.state c.inputHead 0 L A (H c) (D c) pack hs hh moves
  change PCMPreCommit.run p.P X T (readBase c.state) c.inputHead 0 A u=
    PCMDecisionCounter.cfg T (rowBase p.P r+130) c.inputHead 0 B at hU
  have hRun:=pre_run p X T (readBase c.state) c.inputHead (j+1) A (tape T L) out gA (tape_good _ _) hh u safe
  rw [hU,PCMCompositionPhases.liftCounter_cfg,PCMSearchPhase.lift_cfg] at hRun
  have gB:Good B:=(pp 0 (by decide)).good
  have hCommit:=commit_tick p X T L j r c.inputHead B out hr hj hT gB
  refine ⟨u+2,B,by omega,?_,?_,?_⟩
  · rw [show u+2=1+u+1 by omega,iter,iter_add,iter,iter,hf,hRun,hCommit]
    change c'.state=(sourceRow p.P r).dest at he
    change c'.inputHead=moveInput X.length c.inputHead (sourceRow p.P r).inputMove at hh'
    rw [he,hh']
  · exact PCMSimulatedPrefix.packed_congr pp (fun i hi=>(hHeads i hi).symm) (fun i hi a ha=>(hCells i hi a ha).symm)
  · exact TraceScratchPreserve.scratch_after W A 0 L (X.length+1) (H c) (D c) pack moves scratch

theorem frozen_advance (p:Plan) (X:Word) (T L j:Nat) (A:List Nat) (out:Word)
    (hj:j<L) (hT:L<T)
    (pack:Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j)))
    (hs:p.P.q≤(srcRun p.P X L j).state):
    let c:=srcRun p.P X L j
    let c':=srcRun p.P X L (j+1)
    step .search (some (code (spec p))) X
      (cfg2 p.M T (start p c.state+p.W) c.inputHead 0 (j+1) A (tape T L) out)=
      cfg2 p.M T (start p c'.state) c'.inputHead 0 (j+2) A (tape T L) out ∧ c'=c := by
  intro c c'
  have he:c'=c:=by change step .decision (some (PCMDecisionFull.code p.P)) X c=c;exact terminal_frozen hs
  rw [he]
  obtain ⟨s,x,k,l,m,n,z,U,V,W,C,E,hc,hstate,hinput,_⟩:=PCMSimulatedPrefix.shape p.P X L j
  have hi:c.state<p.P.q+2:=by rw [show c=PCMDecisionFull.cfg s x k l m n z U V W C E from hc];change s<p.P.q+2;omega
  have hh:c.inputHead≤X.length+1:=by rw [show c=PCMDecisionFull.cfg s x k l m n z U V W C E from hc];exact hinput
  have hf:=fork_tick p X T L j c.state c.inputHead A out hi (pack 0 (by decide)).good hh (by omega) hT
  rw [if_neg (by omega : j≠L),if_neg (by change p.P.q≤c.state at hs;omega)] at hf
  exact ⟨hf,rfl⟩
#print axioms live_advance
#print axioms frozen_advance
end ATG.PaperII.TraceAdvance
