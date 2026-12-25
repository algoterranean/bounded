import PaperIIPCMPermitTableAlgebra
import PaperIIPCMParamFinishBase

/-! The actual parameterized cyclic table uses context-first pairs;
the permit algebra uses index-first pairs. Both directions here are
literal native pair projections/re-composition, not a compiler axiom. -/
namespace ATG.PaperII.PCMPermitTableAdapter
open PaperI.Native PCMKernelClosure PCMPermitTableAlgebra

def swapRaw (w:Word):Word := pairRaw (right w) (left w)
theorem swapRaw_rep : WRep swapRaw := PCMPairFull.pair _ _ PCMRight.right_rep PCMLeft.left_rep

theorem adapt
    (h:∀ f,WRep f→WRep (PCMParamFinishCore.paramTable f)) : PTable := by
  intro f hf
  let g := fun w=>f (swapRaw w)
  have hg:WRep g:=PCMWordCompFull.wordComp f swapRaw hf swapRaw_rep
  have hcomp:=PCMWordCompFull.wordComp (PCMParamFinishCore.paramTable g) swapRaw (h g hg) swapRaw_rep
  have he:(fun w=>PCMParamFinishCore.paramTable g (swapRaw w))=paramTable f:=by
    funext w
    simp [PCMParamFinishCore.paramTable,paramTable,g,swapRaw,left_pair,right_pair,PCMTablesUnaryGrow.unary]
  rw [he] at hcomp
  exact hcomp

#print axioms swapRaw_rep
#print axioms adapt
end ATG.PaperII.PCMPermitTableAdapter
