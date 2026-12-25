import PaperIVBalancedEmitExact1081
import PaperIVBalancedSparseLiteral1081

/-! Checked proof-theoretic transfer of actual model omissions and
truths along the literal bounded V0 equivalences. These are conditional
transport principles, not an independently constructed LOC countermodel. -/
namespace ATG.PaperIVBalanced1081
open ATG.TwoSorted FullFormula
open PaperIVBalanced1079
open PaperIVBalanced1080

theorem rectOnly_iff_rankOnly (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s rectOnly ↔ Holds M n s rankOnly :=
  (rectOnly_iff_vectorOnly M HV n s).trans (rankOnly_iff_vectorOnly M HV n s).symm

theorem sparse_rank_nonproof_of_vector_omission (M : Model) (T : FullFormula→Prop)
    (hT : Satisfies M T) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M)
    (hno : ¬Holds M n s vectorOnly) : ¬Provable T sparseRankOnly := by
  apply countermodel_nonproof M hT n s
  intro h
  obtain ⟨Z,hZ⟩:=(sparseRankOnly_iff_sparseVectorOnly M HV n s).mp h
  change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec) at hZ
  rw [eval_subBound] at hZ
  apply hno
  refine ⟨Z,?_⟩
  change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
  rw [eval_subBound]
  exact hZ.2

theorem sparse_rank_independence_from_vector_models (M N : Model) (T : FullFormula→Prop)
    (hM : Satisfies M T) (hN : Satisfies N T)
    (HVM : Satisfies M V0.Axiom) (HVN : Satisfies N V0.Axiom)
    (n : NEnv M) (s : SEnv M) (n' : NEnv N) (s' : SEnv N)
    (hno : ¬Holds M n s vectorOnly) (hy : Holds N n' s' sparseVectorOnly) :
    ¬Provable T sparseRankOnly ∧ ¬Provable T (.not sparseRankOnly) := by
  refine ⟨sparse_rank_nonproof_of_vector_omission M T hM HVM n s hno,?_⟩
  exact countermodel_nonproof N hN n' s'
    (fun h=>h ((sparseRankOnly_iff_sparseVectorOnly N HVN n' s').mpr hy))

theorem rect_rank_nonproof_of_vector_omission (M : Model) (T : FullFormula→Prop)
    (hT : Satisfies M T) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M)
    (hno : ¬Holds M n s vectorOnly) :
    ¬Provable T rectOnly ∧ ¬Provable T rankOnly := by
  constructor
  · exact countermodel_nonproof M hT n s (fun h=>hno ((rectOnly_iff_vectorOnly M HV n s).mp h))
  · exact countermodel_nonproof M hT n s (fun h=>hno ((rankOnly_iff_vectorOnly M HV n s).mp h))

end ATG.PaperIVBalanced1081
