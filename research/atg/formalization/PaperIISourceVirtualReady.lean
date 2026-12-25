import PaperIISourceGeneratorPhysicalWire
/-! Exact handoff condition between the actual generated wire and
second-source physical interpreter. All five initial sectors are
explicit real physical representations, not an assumed verdict
or precomputed source result. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceVirtualReady
open PaperI.Native ATG.PaperII.SourceVirtualInput ATG.PaperII.SourceVirtualWhole
open ATG.PaperII.SourceVirtualPhysicalRun
open ATG.PaperII.PCMFiveSector (Packed offset)
open ATG.PaperII.PCMVirtualSector (Sector)
open ATG.PaperII.PCMSimulatedPrefix (H D)
open ATG.PaperII.PCMClockSplice (zeroTape)
abbrev Bits := PaperI.Native.Bits

/-- Data before the second source starts: two actual cleared virtual
work sectors, immutable first-source data and left marker at virtual
origin, and blank output sector. -/
structure Ready (A:List Nat) (b L:Nat) (F:Bits) : Prop where
  work0 : Sector A (offset b L 0) L 0 (fun _=>0)
  work1 : Sector A (offset b L 1) L 0 (fun _=>0)
  input : Sector A (offset b L 2) L 0 (fun j=>(inputTape L F).getD j 0)
  origin : Sector A (offset b L 3) L 0 (fun j=>(originTape L).getD j 0)
  output : Sector A (offset b L 4) L 0 (fun _=>0)

theorem ready_pack (P:Search) (F G:Bits) (L ext b:Nat) (A:List Nat)
    (ready:Ready A b L F) :
    Packed A b L (H (run P F G L ext 0)) (D (run P F G L ext 0)) := by
  unfold run
  rw [ATG.PaperII.FairProducer.iterate,ATG.PaperII.PCMSearchTwin.initial_cfg,lift_cfg]
  intro i hi
  have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · have h:=ready.work0
    exact ⟨h.head,h.room,h.left,h.right,h.flags,fun j hj=>by simpa [D,ATG.PaperII.PCMDecisionFull.cfg] using h.cells j hj,h.good⟩
  · have h:=ready.work1
    exact ⟨h.head,h.room,h.left,h.right,h.flags,fun j hj=>by simpa [D,ATG.PaperII.PCMDecisionFull.cfg] using h.cells j hj,h.good⟩
  · exact ready.input
  · exact ready.origin
  · have h:=ready.output
    exact ⟨h.head,h.room,h.left,h.right,h.flags,fun j hj=>by simpa [D,ATG.PaperII.PCMDecisionFull.cfg,ATG.PaperII.PCMSearchBuffer.buffer] using h.cells j hj,h.good⟩

theorem continue_ready (P:Search) (F G:Bits) (L ext T b n:Nat) (A:List Nat)
    (hr:Ready A b L F) (hL:F.length+1≤L) (he:ext≤G.length+1) (hn:n≤L) :
    ∃ u B,u≤n*(40*L+152) ∧
      ATG.PaperII.PCMCutoff.iter (step .decision (some (ATG.PaperII.PCMDecisionCounter.code
        (ATG.PaperII.PCMSourceSimulator.spec (spec P)))) G)
        (ATG.PaperII.PCMDecisionCounter.cfg T 0 ext b A) u=
        ATG.PaperII.PCMDecisionCounter.cfg T (ATG.PaperII.PCMSourceSimulator.dest (spec P)
          (ATG.PaperII.PCMSearchBuffer.srun P F L n).state) ext b B ∧
      Sector B (offset b L 4) L (ATG.PaperII.PCMSearchBuffer.srun P F L n).output.length
        (fun j=>(ATG.PaperII.PCMSearchBuffer.buffer L (ATG.PaperII.PCMSearchBuffer.srun P F L n).output).getD j 0) :=
  physical_outputs P F G L ext T b n A hL he hn (ready_pack _ _ _ _ _ _ _ hr)

#print axioms ready_pack
#print axioms continue_ready
end ATG.PaperII.SourceVirtualReady
