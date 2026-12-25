import PaperIITraceSearchOutput
/-! Complete physical search-source row, including the actual buffered output. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceSearchRow
open PaperI.Native PCMSearchTwin
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMSearchPhase (cfg2)
open PCMNativePhaseList (Phase offset spec)
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open PCMSimulatedPrefix (H D)
open ProducerTraceLayout (rowBits)
open TraceSectorMany (bits)
open PCMSearchBuffer (lift buffer)
def phases (q s:Nat) (M:Bool):List Phase:=
  TraceRowPrefix.phases q s M++TraceWorkFields.phases 2 M++TraceSearchOutput.phases M

theorem first_heads (L s h k l:Nat) (U V:List Nat) (Y:Word):
    bits .heads (H (lift L (cfg L s h k l U V Y))) (D (lift L (cfg L s h k l U V Y))) L 0 2=
    oneHot (L+1) k++oneHot (L+1) l := by
  simp [bits,TraceSectorLayout.heads_bits,H,lift,PCMDecisionFull.cfg,cfg,List.range_succ]

theorem first_cells (L s h k l:Nat) (U V:List Nat) (Y:Word)
    (hU:U.length=L+1) (hV:V.length=L+1):
    bits .cells (H (lift L (cfg L s h k l U V Y))) (D (lift L (cfg L s h k l U V Y))) L 0 2=
    (U.map (beBits 2)).flatten++(V.map (beBits 2)).flatten := by
  rw [show bits .cells (H (lift L (cfg L s h k l U V Y))) (D (lift L (cfg L s h k l U V Y))) L 0 2=
    bits .cells (H (cfg L s h k l U V Y)) (D (cfg L s h k l U V Y)) L 0 2 by
      simp [bits,TraceSectorLayout.cells_bits,D,lift,PCMDecisionFull.cfg,cfg,List.range_succ]]
  rw [TraceDecisionRow.cells_layout (cfg L s h k l U V Y) L 2 rfl]
  · simp [cfg]
  · simp [cfg,hU,hV]

theorem searchRow (pre post:List Phase) (q:Nat) (M:Bool) (X:Word)
    (T L l:Nat) (A B:List Nat) (s h k j:Nat) (U V:List Nat) (Y out:Word)
    (hh:h≤X.length+1) (gB:Good B)
    (pack:Packed A 0 L (H (lift L (cfg L s h k j U V Y))) (D (lift L (cfg L s h k j U V Y))))
    (scratch:TraceInputHead.Scratch A (sectorOffset 0 L 5) (X.length+1))
    (hU:U.length=L+1) (hV:V.length=L+1) (hY:Y.length≤L) :
    ∃ t≤q+2*X.length+62*L+190,
      iter (step .search (some (code (spec (pre++phases q s M++post)))) X)
        (cfg2 M T (offset pre) h 0 l A B out) t=
      cfg2 M T (offset (pre++phases q s M)) h 0 l A B
        (out++rowBits (encodeWire .search q X.length L (cfg L s h k j U V Y))) := by
  let c:=lift L (cfg L s h k j U V Y)
  let p:=TraceRowPrefix.phases q s M
  let w:=TraceWorkFields.phases 2 M
  let e:=TraceSearchOutput.phases M
  let pre1:=pre++p
  let pre2:=pre1++w
  let full:=pre++phases q s M++post
  let o1:=out++oneHot (q+2) s++oneHot (X.length+2) h
  let o2:=o1++bits .heads (H c) (D c) L 0 2++bits .cells (H c) (D c) L 0 2
  obtain ⟨u,hu,hRunU⟩:=TraceRowPrefix.prefixSegment pre (w++e++post) q s M X T L h l A B
    (H c) (D c) out hh gB pack scratch
  obtain ⟨v,hv,hRunV⟩:=TraceWorkFields.workSegment pre1 (e++post) 2 M X T L h l A B (H c) (D c) o1 hh gB pack (by decide)
  obtain ⟨z,hz,hRunZ⟩:=TraceSearchOutput.outputSegment pre2 post M X T L h l A B (H c) (D c) o2 Y hh gB pack (by rfl) (by intro i;rfl) hY
  let G:=step .search (some (code (spec full))) X
  have h1:iter G (cfg2 M T (offset pre) h 0 l A B out) u=cfg2 M T (offset pre1) h 0 l A B o1:=by
    simpa [G,full,phases,p,w,e,pre1,o1,List.append_assoc] using hRunU
  have h2:iter G (cfg2 M T (offset pre1) h 0 l A B o1) v=cfg2 M T (offset pre2) h 0 l A B o2:=by
    simpa [G,full,phases,p,w,e,pre1,pre2,o2,List.append_assoc] using hRunV
  have h3:iter G (cfg2 M T (offset pre2) h 0 l A B o2) z=cfg2 M T (offset (pre++phases q s M)) h 0 l A B
    (o2++oneHot (L+1) Y.length++Y++List.replicate (L+1-Y.length) false):=by
    simpa [G,full,phases,p,w,e,pre1,pre2,List.append_assoc] using hRunZ
  refine ⟨u+v+z,by omega,?_⟩
  change iter G _ _=_
  rw [iter_add,iter_add,h1,h2,h3]
  dsimp only [o2,c]
  rw [first_heads,first_cells _ _ _ _ _ _ _ _ hU hV]
  simp [o1,rowBits,encodeWire,cfg,List.append_assoc]
#print axioms first_heads
#print axioms first_cells
#print axioms searchRow
end ATG.PaperII.TraceSearchRow
