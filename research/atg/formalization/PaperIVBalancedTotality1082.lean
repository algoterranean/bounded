import PaperIVBalancedUniform1082

/-! Closed old-language totality statements for legal width-three
homogeneous vector inputs and legal degree/width-three normalized
rank-only inputs. Uniform compiler yields exact semantic equivalence
in EVERY bare V0 model; conditional nonproof transfers therefore need
no implementation premise. No syntactic completeness theorem is assumed. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail
open ATGPaperIIIV0Arith
open PaperIVBalanced1081 PaperIVBalanced1079

def WidthTotal : FullFormula :=
  .implies (.bounded (.and inputWellFormed rowWidth)) vectorOnly

def SparseRankTotal : FullFormula :=
  .implies (.bounded (.and inputWellFormed sparseInput)) sparseRankOnly

def WidthTotalClosed : FullFormula := .allN (.allN (.allS WidthTotal))
def SparseRankTotalClosed : FullFormula := .allN (.allN (.allS SparseRankTotal))

theorem substEnv_general (M : Model) (s : SEnv M) (W : M.Str) :
    subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=strEnv (s 0) W := by
  funext i
  by_cases h:i=0 <;> simp [subSEnv,push,strEnv,h]

theorem vectorOnly_env (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s vectorOnly ↔ Holds M (numEnv (n 0) (n 1)) (fun _=>s 0) vectorOnly := by
  constructor <;> rintro ⟨W,hW⟩ <;> refine ⟨W,?_⟩
  all_goals
    change Eval M _ (push W _) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hW ⊢
    rw [eval_subBound,substEnv_general] at hW ⊢
    simp only [subNEnv,evalTerm,vectorSpec,Eval,inputWF_semantics,vectorLayout_semantics,rowChecks_semantics] at *
  all_goals simpa [numEnv,strEnv] using hW

theorem sparseRankOnly_env (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s sparseRankOnly ↔ Holds M (numEnv (n 0) (n 1)) (fun _=>s 0) sparseRankOnly := by
  constructor <;> rintro ⟨W,hW⟩ <;> refine ⟨W,?_⟩
  all_goals
    change Eval M _ (push W _) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec) at hW ⊢
    rw [eval_subBound,substEnv_general] at hW ⊢
    change (Eval M _ _ rowWidth ∧ Eval M _ _ coordinateDegree) ∧
      Eval M _ _ inputWellFormed ∧ Eval M _ _ matrixLayout ∧ Eval M _ _ (rowChecks true) at hW ⊢
    rw [rowWidth_semantics,coordinateDegree_semantics,inputWF_semantics,matrixLayout_semantics,rowChecks_semantics] at hW ⊢
    simpa [subNEnv,evalTerm,numEnv,strEnv] using hW

theorem widthTotal_env (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s WidthTotal ↔ Holds M (numEnv (n 0) (n 1)) (fun _=>s 0) WidthTotal := by
  change (Eval M n s inputWellFormed ∧ Eval M n s rowWidth→Holds M n s vectorOnly) ↔ _
  rw [vectorOnly_env]
  change (_→_) ↔ (Eval M (numEnv (n 0) (n 1)) (fun _=>s 0) inputWellFormed ∧
    Eval M (numEnv (n 0) (n 1)) (fun _=>s 0) rowWidth→_)
  rw [inputWF_semantics,rowWidth_semantics,inputWF_semantics,rowWidth_semantics]
  rfl

theorem sparseRankTotal_env (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s SparseRankTotal ↔ Holds M (numEnv (n 0) (n 1)) (fun _=>s 0) SparseRankTotal := by
  change (Eval M n s inputWellFormed ∧ (Eval M n s rowWidth ∧ Eval M n s coordinateDegree)→Holds M n s sparseRankOnly) ↔ _
  rw [sparseRankOnly_env]
  change (_→_) ↔ (Eval M (numEnv (n 0) (n 1)) (fun _=>s 0) inputWellFormed ∧
    (Eval M (numEnv (n 0) (n 1)) (fun _=>s 0) rowWidth ∧
     Eval M (numEnv (n 0) (n 1)) (fun _=>s 0) coordinateDegree)→_)
  rw [inputWF_semantics,rowWidth_semantics,coordinateDegree_semantics,inputWF_semantics,rowWidth_semantics,coordinateDegree_semantics]
  rfl

theorem widthTotalClosed_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s WidthTotalClosed ↔ ∀ r m I,Holds M (numEnv r m) (fun _=>I) WidthTotal := by
  change (∀ m r I,Holds M (push r (push m n)) (push I s) WidthTotal) ↔ _
  constructor
  · intro h r m I
    exact (widthTotal_env M _ _).mp (h m r I)
  · intro h m r I
    exact (widthTotal_env M _ _).mpr (h r m I)

theorem sparseRankTotalClosed_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s SparseRankTotalClosed ↔ ∀ r m I,Holds M (numEnv r m) (fun _=>I) SparseRankTotal := by
  change (∀ m r I,Holds M (push r (push m n)) (push I s) SparseRankTotal) ↔ _
  constructor
  · intro h r m I
    exact (sparseRankTotal_env M _ _).mp (h m r I)
  · intro h m r I
    exact (sparseRankTotal_env M _ _).mpr (h r m I)

theorem totality_equivalence (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s WidthTotalClosed ↔ Holds M n s SparseRankTotalClosed := by
  rw [widthTotalClosed_semantics,sparseRankTotalClosed_semantics]
  constructor
  · intro h r m I
    change (_ ∧ _)→Holds M (numEnv r m) (fun _=>I) sparseRankOnly
    rintro ⟨hlegal,hsp⟩
    have hy:=h r m I ⟨hlegal,hsp.1⟩
    obtain ⟨Z,hZ⟩:=hy
    apply (sparseRankOnly_iff_sparseVectorOnly M HV _ _).mpr
    refine ⟨Z,?_⟩
    change Eval M (numEnv r m) (push Z (fun _=>I)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hZ
    change Eval M (numEnv r m) (push Z (fun _=>I)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec)
    rw [eval_subBound,substEnv M I Z] at hZ ⊢
    exact ⟨(sparseInput_independent M (numEnv r m) I I Z).mp hsp,hZ⟩
  · intro h r m I
    change (_ ∧ _)→Holds M (numEnv r m) (fun _=>I) vectorOnly
    rintro ⟨hlegal,hwidth⟩
    obtain ⟨rp,O,hD,hO,hle,hsp,he⟩:=uniform_emitted_sparse_reduction M HV r m I hlegal hwidth
    exact he.mp (h rp (outRowsM M r m) O ⟨hle,hsp⟩)

theorem sparse_totality_nonproof_of_width_countermodel (M : Model) (T : FullFormula→Prop)
    (HV : Satisfies M V0.Axiom) (hT : Satisfies M T) (n : NEnv M) (s : SEnv M)
    (hno : ¬Holds M n s WidthTotalClosed) : ¬Provable T SparseRankTotalClosed :=
  countermodel_nonproof M hT n s (fun h=>hno ((totality_equivalence M HV n s).mpr h))

theorem width_totality_nonproof_of_sparse_countermodel (M : Model) (T : FullFormula→Prop)
    (HV : Satisfies M V0.Axiom) (hT : Satisfies M T) (n : NEnv M) (s : SEnv M)
    (hno : ¬Holds M n s SparseRankTotalClosed) : ¬Provable T WidthTotalClosed :=
  countermodel_nonproof M hT n s (fun h=>hno ((totality_equivalence M HV n s).mp h))

end ATG.PaperIVBalanced1082
