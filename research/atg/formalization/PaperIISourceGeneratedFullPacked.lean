import PaperIISourcePackedTwinLift
/-! First generator is physically executed by the existing genuine
two-work packed clocked interpreter. Its third and fourth sectors
contain the exact wire word and origin track for second-source
read-only substitution; fifth sector is blank. This does not yet
execute the intervening physical first-two-sector reset. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceGeneratedFullPacked
open PaperI.Native
open ATG.PaperII.SourceVirtualInput ATG.PaperII.SourceGeneratorWireWhole
open ATG.PaperII.PCMVirtualSector (Sector)
open ATG.PaperII.PCMFiveSector (offset)
open ATG.PaperII.PCMSimulatedPrefix (srcRun H D)
open ATG.PaperII.PCMSearchBuffer (srun)
open ATG.PaperII.SourceSerialPhase (iter_eq)
abbrev Bits := PaperI.Native.Bits

theorem generated_all (P:Search) (d:Nat) (F:Bits) (T:Nat)
    (hT:offset 0 ((F.length+2)^d) 5≤T) :
    let L:=(F.length+2)^d
    let v:=srun P F L (L-1)
    let R:=GenSpec P
    let q:=ATG.PaperII.PCMTwoClockWrapper.q R d
    ∃ t k B,t≤ATG.PaperII.PCMPolynomialClock.elapsed (F.length+2) d+
      (15*L+31)+(10*L+31)+L*(40*L+152)+1 ∧
      v.output.length+1≤L ∧
      ATG.PaperII.PCMCutoff.iter (step .decision
        (some (ATG.PaperII.PCMDecisionTwin.code (ATG.PaperII.PCMTwoClockWrapper.spec R d))) F)
        (initial .decision (some (ATG.PaperII.PCMDecisionTwin.code (ATG.PaperII.PCMTwoClockWrapper.spec R d))) T) t=
      ATG.PaperII.PCMReuseTwin.cfg2 (ATG.PaperII.PCMTwoClockWrapper.swap d) T
        (if v.state==P.q then q else q+1) v.inputHead 0 k B (ATG.PaperII.PCMRight.tape T L) ∧
      ATG.PaperII.PCMFiveSector.Packed B 0 L (H (srcRun R F L L)) (D (srcRun R F L L)) ∧
      Sector B (offset 0 L 2) L (v.output.length+1) (fun j=>(inputTape L v.output).getD j 0) ∧
      Sector B (offset 0 L 3) L (v.output.length+1) (fun j=>(originTape L).getD j 0) ∧
      Sector B (offset 0 L 4) L 0 (fun j=>(ATG.PaperII.PCMClockSplice.zeroTape L).getD j 0) := by
  intro L v R q
  have hL:0<L:=Nat.pow_pos (by omega)
  have hEq:srcRun R F L L=genRun P F L (L-1):=by
    unfold genRun srcRun
    rw [iter_eq,show L-1+1=L by omega]
  have hwire:=exact_wires P F L (L-1) (by omega)
  obtain ⟨hs,hi,h2,h3,h4,hd2,hd3,hd4⟩:=hwire
  have hV:srcRun R F L L=ATG.PaperII.SourceGeneratorWire.lift L v:=by
    rw [hEq,gen_exact P F L (L-1) (by omega)]
  have hvlen:v.output.length≤L-1:=by
    obtain ⟨s,h,k,l,A,B,out,hcfg,_,hlen,_,_⟩:=ATG.PaperII.PCMSearchBuffer.exact_buffer P F L (L-1) (by omega)
    change (srun P F L (L-1)).output.length≤_
    rw [hcfg]
    exact hlen
  obtain ⟨t,k,B,ht,hr,hpack⟩:=ATG.PaperII.PCMClockedPackedOutput.full_run_packed R d F T hT
  change ATG.PaperII.PCMCutoff.iter _ _ t=ATG.PaperII.PCMReuseTwin.cfg2
    (ATG.PaperII.PCMTwoClockWrapper.swap d) T
      (if (srcRun R F L L).state==R.q then q else q+1)
      (srcRun R F L L).inputHead 0 k B (ATG.PaperII.PCMRight.tape T L) at hr
  have hstate:(srcRun R F L L).state=1+v.state:=by rw [hEq];exact hs
  have hinput:(srcRun R F L L).inputHead=v.inputHead:=by rw [hEq];exact hi
  rw [hstate,hinput] at hr
  have hb:((1+v.state)==R.q)=(v.state==P.q):=by
    change ((1+v.state)==P.q+1)=(v.state==P.q)
    by_cases h:v.state=P.q
    · rw [h]; simp [Nat.add_comm]
    · have h':1+v.state≠P.q+1:=by omega
      simp [h,h',beq_eq_false_iff_ne]
  rw [hb] at hr
  refine ⟨t,k,B,ht,by omega,hr,hpack,?_,?_,?_⟩
  · have hh:=hpack 2 (by decide)
    rw [hEq] at hh
    change Sector B _ _ ((genRun P F L (L-1)).workHeads.getD 2 0)
      (fun j=>((genRun P F L (L-1)).workCells.getD 2 []).getD j 0) at hh
    rwa [h2,hd2] at hh
  · have hh:=hpack 3 (by decide)
    rw [hEq] at hh
    change Sector B _ _ ((genRun P F L (L-1)).workHeads.getD 3 0)
      (fun j=>((genRun P F L (L-1)).workCells.getD 3 []).getD j 0) at hh
    rwa [h3,hd3] at hh
  · have hh:=hpack 4 (by decide)
    rw [hEq] at hh
    change Sector B _ _ ((genRun P F L (L-1)).workHeads.getD 4 0)
      (fun j=>((genRun P F L (L-1)).workCells.getD 4 []).getD j 0) at hh
    rwa [h4,hd4] at hh

#print axioms generated_all
end ATG.PaperII.SourceGeneratedFullPacked
