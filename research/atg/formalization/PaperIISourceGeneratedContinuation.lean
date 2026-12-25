import PaperIISourceGeneratedFullPacked
/-! Two genuine native phases after first generator terminal: reset and
second source. The same first source generated word supplies the only
second input; old source work is erased and the external clock tape is
kept unchanged. These exact phase equations allow relinking into a
larger search table. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceGeneratedContinuation
open PaperI.Native PCMVirtualSector
open PCMFiveSector (offset Packed)
open SourceVirtualInput (Search inputTape originTape)
open SourceVirtualReady (Ready continue_ready)
open SourcePackedResetFive (reset resetSpec)
open SourcePackedResetReady (reset_ready)
open SourcePackedTwinLift (spec lift exact_run)
open PCMCutoff (iter)
abbrev Bits:=PaperI.Native.Bits

theorem generated_reset (G F:Bits) (T x b L l:Nat) (A B:List Nat)
    (H:Nat→Nat) (D:Nat→Nat→Nat) (pack:Packed A b L H D) (hx:x≤G.length+1)
    (hB:PCMClockSplice.Good B)
    (h2:Sector A (offset b L 2) L (H 2) (fun j=>(inputTape L F).getD j 0))
    (h3:Sector A (offset b L 3) L (H 3) (fun j=>(originTape L).getD j 0))
    (h4:Sector A (offset b L 4) L (H 4) (fun _=>0)) :
    let C:=reset A b L 5
    iter (step .decision (some (PCMDecisionTwin.code (spec resetSpec))) G)
      (PCMDecisionTwin.cfg T 0 x b l A B) (20*L+56)=
      PCMDecisionTwin.cfg T resetSpec.q x b l C B ∧ Ready C b L F := by
  intro C
  have hd2:∀ j≤L,D 2 j=(inputTape L F).getD j 0:=by
    intro j hj;rw [←(pack 2 (by decide)).cells j hj,h2.cells j hj]
  have hd3:∀ j≤L,D 3 j=(originTape L).getD j 0:=by
    intro j hj;rw [←(pack 3 (by decide)).cells j hj,h3.cells j hj]
  have hd4:∀ j≤L,D 4 j=0:=by
    intro j hj;rw [←(pack 4 (by decide)).cells j hj,h4.cells j hj]
  obtain ⟨hr,ready⟩:=reset_ready G F T x b L A H D pack hx hd2 hd3 hd4
  have h:=exact_run resetSpec G T 0 x b l A B (pack 0 (by decide)).good hB (20*L+56)
  change SourcePackedTwinLift.run resetSpec G T 0 x b A (20*L+56)=_ at hr
  rw [hr,SourcePackedTwinLift.lift_cfg] at h
  exact ⟨h,ready⟩

/-- Actual track heads need not be named in the generator's packing;
only their cell data matter for the reset. -/
theorem generated_reset_anyhead (G F:Bits) (T x b L l:Nat) (A B:List Nat)
    (H:Nat→Nat) (D:Nat→Nat→Nat) (pack:Packed A b L H D) (hx:x≤G.length+1)
    (hB:PCMClockSplice.Good B) (h h' h'':Nat)
    (h2:Sector A (offset b L 2) L h (fun j=>(inputTape L F).getD j 0))
    (h3:Sector A (offset b L 3) L h' (fun j=>(originTape L).getD j 0))
    (h4:Sector A (offset b L 4) L h'' (fun _=>0)) :
    let C:=reset A b L 5
    iter (step .decision (some (PCMDecisionTwin.code (spec resetSpec))) G)
      (PCMDecisionTwin.cfg T 0 x b l A B) (20*L+56)=
      PCMDecisionTwin.cfg T resetSpec.q x b l C B ∧ Ready C b L F := by
  intro C
  have hd2:∀ j≤L,D 2 j=(inputTape L F).getD j 0:=by
    intro j hj;rw [←(pack 2 (by decide)).cells j hj,h2.cells j hj]
  have hd3:∀ j≤L,D 3 j=(originTape L).getD j 0:=by
    intro j hj;rw [←(pack 3 (by decide)).cells j hj,h3.cells j hj]
  have hd4:∀ j≤L,D 4 j=0:=by
    intro j hj;rw [←(pack 4 (by decide)).cells j hj,h4.cells j hj]
  obtain ⟨hr,ready⟩:=reset_ready G F T x b L A H D pack hx hd2 hd3 hd4
  have he:=exact_run resetSpec G T 0 x b l A B (pack 0 (by decide)).good hB (20*L+56)
  change SourcePackedTwinLift.run resetSpec G T 0 x b A (20*L+56)=_ at hr
  rw [hr,SourcePackedTwinLift.lift_cfg] at he
  exact ⟨he,ready⟩

/-- No additional timing oracle: a genuine fixed source prefix of length n
is physically executed within n(40L+152) steps. A known ordinary total
source terminates at its own bound n, hence no fake terminal is introduced. -/
theorem continue_twin (P:Search) (G F:Bits) (T x b L l n:Nat) (A B:List Nat)
    (hr:Ready A b L F) (hB:PCMClockSplice.Good B)
    (hL:F.length+1≤L) (hx:x≤G.length+1) (hn:n≤L) :
    ∃ u C,u≤n*(40*L+152) ∧
      iter (step .decision (some (PCMDecisionTwin.code (spec
        (PCMSourceSimulator.spec (SourceVirtualInput.spec P))))) G)
        (PCMDecisionTwin.cfg T 0 x b l A B) u=
      PCMDecisionTwin.cfg T (PCMSourceSimulator.dest (SourceVirtualInput.spec P)
        (PCMSearchBuffer.srun P F L n).state) x b l C B ∧
      Sector C (offset b L 4) L (PCMSearchBuffer.srun P F L n).output.length
        (fun j=>(PCMSearchBuffer.buffer L (PCMSearchBuffer.srun P F L n).output).getD j 0) := by
  obtain ⟨u,C,hu,hRun,hOut⟩:=continue_ready P F G L x T b n A hr hL hx hn
  have he:=exact_run (PCMSourceSimulator.spec (SourceVirtualInput.spec P)) G T 0 x b l A B
      hr.work0.good hB u
  change SourcePackedTwinLift.run _ _ _ _ _ _ _ _=_ at hRun
  rw [hRun,SourcePackedTwinLift.lift_cfg] at he
  exact ⟨u,C,hu,he,hOut⟩
#print axioms generated_reset
#print axioms generated_reset_anyhead
#print axioms continue_twin
end ATG.PaperII.SourceGeneratedContinuation
