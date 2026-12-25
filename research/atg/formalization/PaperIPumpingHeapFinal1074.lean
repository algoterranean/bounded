import PaperIPumpingHeapShape1074
import PaperIPumpingHeapRows1074
import PaperIPumpingReverse1073

/-! Actual complete literal heap positive parse, from represented
power n in arbitrary bare V0. All seven physical fields are constructed
by bounded comprehension and every local row is checked. -/
namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GrammarTreeBundle ATG.GrammarClosed
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingTables1073
open ATG.PaperIPumpingReverse1073 ATG.PaperIPumpingLiteral1072
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATG.GuardedResourcePrograms
set_option maxHeartbeats 1500000

theorem heap_positive (M : Model) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
    (j J n w m e z : M.Num) (D G W T B X : M.Str)
    (hn : Rel M cnExp ss j n) (hj : strict M j J)
    (hX : ∀ i,strict M i n→¬M.bit i X)
    (HT : ∀ a t,M.bit (pairM M a t) T↔termRule M a t)
    (HB : ∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c) :
    ∃ P,Eval M (N M (suc M J) w m e z n) (S M D G W T B P X) tree := by
  let A:=basic_facts M HV ss
  obtain ⟨N',P,hN,hpos,shape,root,get⟩:=heap_data A HV ss j J n hn hj
  have h2 : nv M 2=M.add M.one M.one := by
    rw [nv_two A HV ss];rfl
  have hN' : suc M N'=M.mul (nv M 2) n := by
    rw [hN,two_mul A HV ss];rfl
  have hr : Check M (suc M J) n N' P X T B :=
    ⟨hpos,hN',shape,root,fun r hr=>heap_row A HV ss j J n N' P X T B hn hj hN hX HT HB get r hr⟩
  have hbound : M.le N' (M.mul (M.add M.one M.one) n) := by
    rw [←h2,←hN']
    exact le_suc A _ _ (le_refl A _)
  exact ⟨P,(tree_model M HV (suc M J) w m e z n D G W T B P X).mpr (Or.inr ⟨N',hbound,hr⟩)⟩

#print axioms heap_positive
end ATG.PaperIPumpingHeapCoords1074
