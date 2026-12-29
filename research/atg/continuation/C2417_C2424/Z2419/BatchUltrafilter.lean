import BatchChain
import PaperIIPCMModel

namespace ATG.PaperII.BatchModel
open ATG.PaperII
open Set Filter

/-- Use archived genuine Mathlib ultrafilter machinery, rather than
assume a Large structure supporting the chosen neighborhoods. -/
theorem batch_ultrafilter (R : Checker) (G : Nat → Nat → List Raw)
    (H : Nat → Nat → Pack) (PSet : (Nat → Prop) → Prop)
    (br : BRCP R G H PSet) (closed : SuccessClosure R G H PSet)
    (initial : Region PSet) :
    ∃ U : Ultrafilter Nat,
      Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ i, (PCMFiniteModel.asLarge U).mem
        (fun m => ValidPack R m (G i m) (H (selected R G H PSet br closed initial i) m)) := by
  let S := fun i => (chain R G H PSet br closed initial i).pred
  obtain ⟨U,hU,hTail⟩ := PCMFiniteModel.nested_ultrafilter S
    (chain_desc R G H PSet br closed initial)
    (fun i => (chain R G H PSet br closed initial i).infinite)
  refine ⟨U,?_,selected_success_U R G H PSet br closed initial _ hU⟩
  intro N
  apply Filter.mem_of_superset (hTail N)
  exact fun m hm => Nat.le_of_lt hm

#print axioms batch_ultrafilter
end ATG.PaperII.BatchModel
