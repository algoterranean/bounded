import PaperIITraceWorkFields
/-! Complete genuine native decision-source wire row emission from a
represented physical five-sector configuration, preserving it exactly.
This combines the actual state/input header and both work passes. The
chronological loop still must invoke this row region at each genuine
source step and maintain the allocated scratch invariant. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.TraceDecisionRow
open PaperI.Native PCMSearchTwin
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMSearchPhase (cfg2)
open PCMNativePhaseList (Phase offset spec)
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open PCMSimulatedPrefix (H D)
open ProducerTraceLayout (rowBits flatMap_eq)
open TraceSectorMany (bits)
open TraceSectorLayout (heads_bits cells_bits)

theorem range_getD {α:Type} (xs:List α) (default:α):
    (List.range xs.length).map (fun j=>xs.getD j default)=xs := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h']

theorem heads_layout (c:Config) (L n:Nat) (hn:c.workHeads.length=n):
    bits .heads (H c) (D c) L 0 n=(c.workHeads.map (oneHot (L+1))).flatten := by
  unfold bits
  simp only [Nat.zero_add,heads_bits,H]
  rw [←hn,show (List.range c.workHeads.length).flatMap (fun j=>oneHot (L+1) (c.workHeads.getD j 0))=
      ((List.range c.workHeads.length).map (fun j=>c.workHeads.getD j 0)).flatMap (oneHot (L+1)) by simp [List.flatMap_map,Function.comp_def],range_getD]
  rfl

theorem cells_layout (c:Config) (L n:Nat) (hn:c.workCells.length=n)
    (hL:∀ xs∈c.workCells,xs.length=L+1):
    bits .cells (H c) (D c) L 0 n=(c.workCells.map (fun xs=>xs.map (beBits 2))).flatMap List.flatten := by
  unfold bits
  simp only [Nat.zero_add,cells_bits,D]
  rw [←hn]
  have he:∀ j∈List.range c.workCells.length,
      (List.range (L+1)).flatMap (fun j'=>beBits 2 ((c.workCells.getD j []).getD j' 0))=
      ((c.workCells.getD j []).map (beBits 2)).flatten := by
    intro j hj
    have hj':j<c.workCells.length:=List.mem_range.mp hj
    have hmem:c.workCells.getD j []∈c.workCells:=by
      rw [show c.workCells.getD j []=c.workCells[j] by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']]
      exact List.getElem_mem _
    rw [←hL _ hmem]
    rw [show (List.range (c.workCells.getD j []).length).flatMap
      (fun j'=>beBits 2 ((c.workCells.getD j []).getD j' 0))=
      ((List.range (c.workCells.getD j []).length).map (fun j'=>(c.workCells.getD j []).getD j' 0)).flatMap (beBits 2) by simp [List.flatMap_map,Function.comp_def],range_getD]
    rfl
  rw [flatMap_eq _ _ _ he]
  rw [show (List.range c.workCells.length).flatMap (fun j=>((c.workCells.getD j []).map (beBits 2)).flatten)=
      ((List.range c.workCells.length).map (fun j=>c.workCells.getD j [])).flatMap (fun xs=>(xs.map (beBits 2)).flatten) by simp [List.flatMap_map,Function.comp_def],range_getD]
  simp [List.flatMap_map,Function.comp_def]

def phases (q s:Nat) (M:Bool):List Phase:=
  TraceRowPrefix.phases q s M++TraceWorkFields.phases 5 M

theorem decisionRow (pre post:List Phase) (q:Nat) (M:Bool) (X:Word)
    (T L l:Nat) (A B:List Nat) (c:Config) (out:Word)
    (hh:c.inputHead≤X.length+1) (gB:Good B)
    (pack:Packed A 0 L (H c) (D c))
    (scratch:TraceInputHead.Scratch A (sectorOffset 0 L 5) (X.length+1))
    (hheads:c.workHeads.length=5) (hcells:c.workCells.length=5)
    (hL:∀ xs∈c.workCells,xs.length=L+1) :
    ∃ t≤q+2*X.length+65*L+182,
      iter (step .search (some (code (spec (pre++phases q c.state M++post)))) X)
        (cfg2 M T (offset pre) c.inputHead 0 l A B out) t=
      cfg2 M T (offset (pre++phases q c.state M)) c.inputHead 0 l A B
        (out++rowBits (encodeWire .decision q X.length L c)) := by
  let p:=TraceRowPrefix.phases q c.state M
  let w:=TraceWorkFields.phases 5 M
  let pre1:=pre++p
  let full:=pre++phases q c.state M++post
  let o1:=out++oneHot (q+2) c.state++oneHot (X.length+2) c.inputHead
  obtain ⟨u,hu,hU⟩:=TraceRowPrefix.prefixSegment pre (w++post) q c.state M X T L c.inputHead l A B
    (H c) (D c) out hh gB pack scratch
  obtain ⟨v,hv,hV⟩:=TraceWorkFields.workSegment pre1 post 5 M X T L c.inputHead l A B (H c) (D c) o1 hh gB pack (by decide)
  let G:=step .search (some (code (spec full))) X
  have hU':iter G (cfg2 M T (offset pre) c.inputHead 0 l A B out) u=
      cfg2 M T (offset pre1) c.inputHead 0 l A B o1:=by
    simpa [G,full,phases,p,w,pre1,o1,List.append_assoc] using hU
  have hV':iter G (cfg2 M T (offset pre1) c.inputHead 0 l A B o1) v=
      cfg2 M T (offset (pre++phases q c.state M)) c.inputHead 0 l A B
      (o1++bits .heads (H c) (D c) L 0 5++bits .cells (H c) (D c) L 0 5):=by
    simpa [G,full,phases,p,w,pre1,List.append_assoc] using hV
  refine ⟨u+v,by omega,?_⟩
  change iter G _ _=_
  rw [iter_add,hU',hV',heads_layout c L 5 hheads,cells_layout c L 5 hcells hL]
  simp [o1,rowBits,encodeWire,List.append_assoc]
#print axioms range_getD
#print axioms heads_layout
#print axioms cells_layout
#print axioms decisionRow
end ATG.PaperII.TraceDecisionRow
