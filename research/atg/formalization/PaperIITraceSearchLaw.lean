import PaperIITraceRowLaws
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

theorem search_rowLaw (P:Spec) (d:Nat) (X:Word) (T L:Nat):
    let p:=plan .search (PCMSearchBuffer.spec P) d
    ∀ j≤L,∀ A:List Nat,∀ out:Word,
      Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j))→
      TraceInputHead.Scratch A (offset 0 L 5) (X.length+1)→
      ∃ u≤P.q+2*X.length+62*L+190,
      iter (step .search (some (code (TraceDispatch.spec p))) X)
        (cfg2 p.M T (start p (srcRun p.P X L j).state) (srcRun p.P X L j).inputHead 0 (j+1) A (tape T L) out) u=
        cfg2 p.M T (start p (srcRun p.P X L j).state+p.W) (srcRun p.P X L j).inputHead
          0 (j+1) A (tape T L) (out++searchPayload P X L j) := by
  intro p j hj A out pack scratch
  let c:=srcRun p.P X L j
  obtain ⟨s,h,k,l,U,V,Y,hcfg,hbuf,hY,gU,gV⟩:=PCMSearchBuffer.exact_buffer P X L j hj
  have hC:c=lift L (cfg L s h k l U V Y):=hbuf.trans (congrArg (lift L) hcfg)
  have hInv:=SourceVirtualWhole.source_inv P X L j
  rw [hcfg] at hInv
  obtain ⟨hstate,hinput,_,_,_,hCells,_⟩:=hInv
  have hs:s<P.q+2:=by change s≤P.q+1 at hstate;omega
  have hh:h≤X.length+1:=hinput
  have hU:U.length=L+1:=(hCells U (by change U∈[U,V];simp)).1
  have hV:V.length=L+1:=(hCells V (by change V∈[U,V];simp)).1
  change Packed A 0 L (H c) (D c) at pack
  rw [hC] at pack
  obtain ⟨u,hu,hRun⟩:=TracePlanRows.searchRow P d X T L (j+1) A (tape T L) s h k l U V Y out hs hh
    (tape_good _ _) pack scratch hU hV (by omega)
  refine ⟨u,hu,?_⟩
  change iter _ (cfg2 p.M T (start p c.state) c.inputHead 0 (j+1) A (tape T L) out) u=_
  have hS:c.state=s:=congrArg Config.state hC
  have hH:c.inputHead=h:=congrArg Config.inputHead hC
  rw [hS,hH]
  have hOut:searchPayload P X L j=rowBits (encodeWire .search P.q X.length L (cfg L s h k l U V Y)):=by
    unfold searchPayload
    rw [hcfg]
  rw [hOut]
  exact hRun
#print axioms search_rowLaw
end ATG.PaperII.TraceRowLaws
