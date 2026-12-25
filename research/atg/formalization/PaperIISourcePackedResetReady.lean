import PaperIISourcePackedResetFive
/-! Actual native reset establishes the exact second-source Ready invariant
from first-source generated data, not an assumed clearing or chosen second
output. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.SourcePackedResetReady
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (offset Packed)
open SourceVirtualInput (inputTape originTape)
open SourceVirtualReady (Ready)
open SourcePackedResetFive (reset resetSpec complete)
open PCMCutoff (iter)
abbrev Bits:=PaperI.Native.Bits

theorem reset_ready (G F:Bits) (T x b L:Nat) (A:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (hx:x≤G.length+1)
    (hd2:∀ j≤L,D 2 j=(inputTape L F).getD j 0)
    (hd3:∀ j≤L,D 3 j=(originTape L).getD j 0)
    (hd4:∀ j≤L,D 4 j=0) :
    let B:=reset A b L 5
    iter (step .decision (some (code resetSpec)) G) (cfg T 0 x b A) (20*L+56)=
      cfg T resetSpec.q x b B ∧ Ready B b L F := by
  intro B
  obtain ⟨hr,hpack⟩:=complete G T x b L A H D pack hx
  refine ⟨hr,⟨?_,?_,?_,?_,?_⟩⟩
  · simpa using hpack 0 (by decide)
  · simpa using hpack 1 (by decide)
  · have h:=hpack 2 (by decide)
    refine ⟨h.head,h.room,h.left,h.right,h.flags,?_,h.good⟩
    intro j hj
    rw [h.cells j hj]; exact hd2 j hj
  · have h:=hpack 3 (by decide)
    refine ⟨h.head,h.room,h.left,h.right,h.flags,?_,h.good⟩
    intro j hj
    rw [h.cells j hj]; exact hd3 j hj
  · have h:=hpack 4 (by decide)
    refine ⟨h.head,h.room,h.left,h.right,h.flags,?_,h.good⟩
    intro j hj
    rw [h.cells j hj]; exact hd4 j hj
#print axioms reset_ready
end ATG.PaperII.SourcePackedResetReady
