import PaperIIPCMTablesUnaryGrow
import PaperIIPCMTablesCycleCount
/-! Exact packed-table loop invariant: consumed output is genuinely erased,
old work is genuinely erased, and an actual one-cell physical write
extends the unary input while preserving the other four sectors. The
next solver input is therefore the next represented unary index. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesIterationReady
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (offset Packed)
open SourceVirtualReady (Ready)
open SourceVirtualInput (inputTape originTape)
open PCMTablesUnaryGrow (unary)
open PCMCutoff (iter)

theorem clear_ready (X:Word) (T x b L i:Nat) (A:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (hx:x≤X.length+1)
    (hd2:∀ j≤L,D 2 j=(inputTape L (unary i)).getD j 0)
    (hd3:∀ j≤L,D 3 j=(originTape L).getD j 0) :
    let C:=PCMTablesClear.reset A b L 5
    iter (step .decision (some (code PCMTablesClear.resetSpec)) X)
      (cfg T 0 x b A) (20*L+56)=cfg T PCMTablesClear.resetSpec.q x b C ∧
    Ready C b L (unary i) := by
  intro C
  obtain ⟨hr,pack'⟩:=PCMTablesClear.complete X T x b L A H D pack hx
  refine ⟨hr,⟨?_,?_,?_,?_,?_⟩⟩
  · simpa using pack' 0 (by decide)
  · simpa using pack' 1 (by decide)
  · have h:=pack' 2 (by decide)
    refine ⟨h.head,h.room,h.left,h.right,h.flags,?_,h.good⟩
    intro j hj
    rw [h.cells j hj];exact hd2 j hj
  · have h:=pack' 3 (by decide)
    refine ⟨h.head,h.room,h.left,h.right,h.flags,?_,h.good⟩
    intro j hj
    rw [h.cells j hj];exact hd3 j hj
  · simpa using pack' 4 (by decide)

theorem grow_ready (X:Word) (T x b L i:Nat) (A:List Nat)
    (ready:Ready A b L (unary i)) (hx:x≤X.length+1) (hi:i+1≤L) :
    let C:=A.set (cell (offset b L 2) (i+1)) 2
    iter (step .decision (some (code PCMTablesUnaryGrow.spec)) X)
      (cfg T 0 x (offset b L 2) A) (2*i+6)=
      cfg T PCMTablesUnaryGrow.spec.q x (cell (offset b L 2) (i+1)) C ∧
    Ready C b L (unary (i+1)) := by
  intro C
  refine ⟨PCMTablesUnaryGrow.grow_run X T x _ L i A hx hi ready.input,⟨?_,?_,?_,?_,?_⟩⟩
  · exact PCMTablesUnaryGrow.grow_preserve A _ L i _ L 0 _ hi ready.work0 (PCMTablesClear.separated b L 2 0 (by decide))
  · exact PCMTablesUnaryGrow.grow_preserve A _ L i _ L 0 _ hi ready.work1 (PCMTablesClear.separated b L 2 1 (by decide))
  · exact PCMTablesUnaryGrow.grow_sector A _ L i hi ready.input
  · exact PCMTablesUnaryGrow.grow_preserve A _ L i _ L 0 _ hi ready.origin (PCMTablesClear.separated b L 2 3 (by decide))
  · exact PCMTablesUnaryGrow.grow_preserve A _ L i _ L 0 _ hi ready.output (PCMTablesClear.separated b L 2 4 (by decide))
#print axioms clear_ready
#print axioms grow_ready
end ATG.PaperII.PCMTablesIterationReady
