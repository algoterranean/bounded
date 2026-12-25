import PaperIISourceVirtualPhysical
/-! Actual physical one-work controller executes every prefix of
the second source on the supplied packed read-only input, with a
polynomial bound on actual physical elapsed steps. The initial
packed sectors, not an externally chosen output, are the only data
premise. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceVirtualPhysicalRun
open PaperI.Native ATG.PaperII.SourceVirtualInput ATG.PaperII.SourceVirtualWhole
open ATG.PaperII.SourceVirtualPhysical
open ATG.PaperII.PCMSimulatedPrefix (H D packed_congr)
open ATG.PaperII.PCMFiveSector (Packed)
open ATG.PaperII.PCMSourceSimulator (dest readBase)
open ATG.PaperII.PCMCutoff (iter iter_add)
abbrev Bits := PaperI.Native.Bits

theorem physical_prefix (P:Search) (F G:Bits) (L ext T b n:Nat) (A:List Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (hn:n≤L)
    (pack:Packed A b L (H (run P F G L ext 0)) (D (run P F G L ext 0))) :
    let c:=run P F G L ext n
    ∃ u B,u≤n*(40*L+152) ∧
      iter (step .decision (some (ATG.PaperII.PCMDecisionCounter.code
        (ATG.PaperII.PCMSourceSimulator.spec (spec P)))) G)
        (ATG.PaperII.PCMDecisionCounter.cfg T 0 ext b A) u=
        ATG.PaperII.PCMDecisionCounter.cfg T (dest (spec P) c.state) ext b B ∧
      Packed B b L (H c) (D c) := by
  dsimp only
  induction n with
  | zero=>
    have h0:(run P F G L ext 0).state=0:=by
      unfold run
      rw [ATG.PaperII.FairProducer.iterate,ATG.PaperII.PCMSearchTwin.initial_cfg]
      rfl
    refine ⟨0,A,by simp,?_,pack⟩
    rw [iter,h0]
    simp [dest,spec,P.pos,readBase]
  | succ n ih=>
    obtain ⟨u,B,hu,hr,hpack⟩:=ih (by omega)
    let c:=run P F G L ext n
    let c':=run P F G L ext (n+1)
    by_cases hs:c.state<P.q
    · obtain ⟨v,C,hv,hvRun,hvPack⟩:=actual_physical_step P F G L ext T b n B hL he (by omega) hs hpack
      refine ⟨u+v,C,?_,?_,hvPack⟩
      · rw [Nat.add_mul,Nat.one_mul]
        omega
      · rw [iter_add,hr]
        have hd:dest (spec P) c.state=readBase c.state:=if_pos hs
        change iter _ (ATG.PaperII.PCMDecisionCounter.cfg T (dest (spec P) c.state) ext b B) v=_
        rw [hd]
        exact hvRun
    · have hterm:(ATG.PaperII.PCMDecisionFull.code (spec P)).q≤c.state:=Nat.le_of_not_gt hs
      have heq:c'=c:=terminal_frozen hterm
      refine ⟨u,B,?_,?_,?_⟩
      · rw [Nat.add_mul,Nat.one_mul];omega
      · change iter _ _ u=ATG.PaperII.PCMDecisionCounter.cfg T (dest (spec P) c'.state) ext b B
        rw [heq];exact hr
      · change Packed B b L (H c') (D c')
        rw [heq];exact hpack

/-- The source's real append output is the fifth physical sector's
data at the final simulated prefix. Its read-only input and origin
tracks remain intact and unchanged. -/
theorem physical_outputs (P:Search) (F G:Bits) (L ext T b n:Nat) (A:List Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (hn:n≤L)
    (pack:Packed A b L (H (run P F G L ext 0)) (D (run P F G L ext 0))) :
    ∃ u B,u≤n*(40*L+152) ∧
      iter (step .decision (some (ATG.PaperII.PCMDecisionCounter.code
        (ATG.PaperII.PCMSourceSimulator.spec (spec P)))) G)
        (ATG.PaperII.PCMDecisionCounter.cfg T 0 ext b A) u=
        ATG.PaperII.PCMDecisionCounter.cfg T (dest (spec P) (ATG.PaperII.PCMSearchBuffer.srun P F L n).state) ext b B ∧
      ATG.PaperII.PCMVirtualSector.Sector B (ATG.PaperII.PCMFiveSector.offset b L 4) L
        (ATG.PaperII.PCMSearchBuffer.srun P F L n).output.length
        (fun j=>(ATG.PaperII.PCMSearchBuffer.buffer L (ATG.PaperII.PCMSearchBuffer.srun P F L n).output).getD j 0) := by
  obtain ⟨u,B,hu,hr,hpack⟩:=physical_prefix P F G L ext T b n A hL he hn pack
  obtain ⟨hs,hinput,h2,h3,h4,hc2,hc3,hc4⟩:=exact_output P F G L ext n hL he hn
  refine ⟨u,B,hu,?_,?_⟩
  · rw [←hs]
    exact hr
  · have hh:=hpack 4 (by decide)
    change ATG.PaperII.PCMVirtualSector.Sector B _ _ ((run P F G L ext n).workHeads.getD 4 0)
      (fun j=>((run P F G L ext n).workCells.getD 4 []).getD j 0) at hh
    rwa [h4,hc4] at hh

#print axioms physical_prefix
#print axioms physical_outputs
end ATG.PaperII.SourceVirtualPhysicalRun
