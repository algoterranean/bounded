import PaperIIPCMClockedPackedOutput

/-! Exact clock-synchronous buffered search compiler wrapped into the
actual two physical work tape native simulator. The physical third
source sector is shown to contain the REAL append-only output of
the old exact-clock execution, with its length and zero suffix.
Source failure remains failure even if the buffer is nonempty. -/
namespace ATG.PaperII.PCMBufferedWrapper
open PaperI.Native
open PCMFiveSector (Packed offset)
open PCMVirtualSector (Sector)
open PCMSearchBuffer (Source srun drun buffer)
open PCMTwoClockWrapper (spec swap q)
open PCMRight (tape)
open PCMReuseTwin (cfg2)
open PCMCutoff (iter iter_add)

theorem actual_buffered_run (P : Source) (d : Nat) (F : Word) (T : Nat)
    (hT:offset 0 ((F.length+2)^d) 5≤T) :
    let b:=F.length+2
    let L:=b^d
    let c:=srun P F L L
    let R:=PCMSearchBuffer.spec P
    let s:=if c.state==P.q then q R d else q R d+1
    ∃ t k A,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 ∧
      c.output.length≤L ∧
      iter (step .decision (some (PCMDecisionTwin.code (spec R d))) F)
        (initial .decision (some (PCMDecisionTwin.code (spec R d))) T) t=
        cfg2 (swap d) T s c.inputHead 0 k A (tape T L) ∧
      Sector A (offset 0 L 0) L (c.workHeads.getD 0 0) (fun j=>(c.workCells.getD 0 []).getD j 0) ∧
      Sector A (offset 0 L 1) L (c.workHeads.getD 1 0) (fun j=>(c.workCells.getD 1 []).getD j 0) ∧
      Sector A (offset 0 L 2) L c.output.length (fun j=>(buffer L c.output).getD j 0) := by
  intro b L c R s
  obtain ⟨v,h,k,l,A,B,out,hcfg,hbuffer,hlen,gA,gB⟩:=PCMSearchBuffer.exact_buffer P F L L (by omega)
  obtain ⟨t,k',Z,ht,hr,hpack⟩:=PCMClockedPackedOutput.full_run_packed R d F T hT
  change drun P F L L=PCMSearchBuffer.lift L c at hbuffer
  change Packed Z 0 L (PCMSimulatedPrefix.H (drun P F L L)) (PCMSimulatedPrefix.D (drun P F L L)) at hpack
  rw [hbuffer] at hpack
  have hv:c.output.length≤L:=by change (srun P F L L).output.length≤L;rw [hcfg];exact hlen
  have hstate:(drun P F L L).state=c.state:=by rw [hbuffer];rfl
  have hhead:(drun P F L L).inputHead=c.inputHead:=by rw [hbuffer];rfl
  change iter (step .decision (some (PCMDecisionTwin.code (spec R d))) F)
        (initial .decision (some (PCMDecisionTwin.code (spec R d))) T) t=
        cfg2 (swap d) T (if (drun P F L L).state==R.q then q R d else q R d+1)
          (drun P F L L).inputHead 0 k' Z (tape T L) at hr
  rw [hstate,hhead] at hr
  refine ⟨t,k',Z,ht,hv,hr,?_,?_,?_⟩
  · exact hpack 0 (by decide)
  · exact hpack 1 (by decide)
  · exact hpack 2 (by decide)

#print axioms actual_buffered_run
end ATG.PaperII.PCMBufferedWrapper
