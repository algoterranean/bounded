import PaperIVBalancedSparse1082

/-! End-to-end actual bounded-model emitted sparse-rank reduction.
For any legal three-slot homogeneous source with row width ≤3, bare V0
constructs the actual marked rectangular coefficient word, now proved
legal and of bounded row/coordinate incidence, and proves a precise
model-level equivalence with the original normalized vector witness.
No source solvability or counting/coverage premise is hidden. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith
open PaperIVBalanced1081 PaperIVBalanced1079

def numEnv {M : Model} (r m : M.Num) : NEnv M := fun i=>if i=0 then r else m
def strEnv {M : Model} (I W : M.Str) : SEnv M := fun i=>if i=0 then I else W

theorem rect_vectorLayout_iff (M : Model) (r m rp : M.Num) (I O W : M.Str)
    (hD : suc M rp=rectAreaM M r m) :
    Eval M (numEnv rp (outRowsM M r m)) (strEnv O W) vectorLayout ↔
      Eval M (numEnv r m) (strEnv I W) rectLayoutFormula := by
  rw [vectorLayout_semantics]
  change VLayout M rp W ↔ _
  rw [show rectLayoutFormula=((and (le (len 1) (succ (rectArea (free 0) (free 1))))
    (and (bit (rectArea (free 0) (free 1)) 1) (bit zero 1))) 0) from rfl,rect_layout_sem]
  change VLayout M rp W ↔ RectLayout M r m W
  unfold VLayout RectLayout
  rw [hD]

theorem emitted_vectorSpec_iff (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O)
    (hI : Eval M (numEnv r m) (strEnv I W) inputWellFormed) :
    Eval M (numEnv rp (outRowsM M r m)) (strEnv O W) vectorSpec ↔
      Eval M (numEnv r m) (strEnv I W) rectSpec := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  have hl:=rect_vectorLayout_iff M r m rp I O W hD
  have hr:=actual_emitted_rows_iff M HV r m rp I O W hD hO
  constructor
  · rintro ⟨_,hl',hr'⟩
    obtain ⟨hc,hs⟩:=hr.mp hr'
    exact ⟨hI,hl.mp hl',hc,hs⟩
  · rintro ⟨hI',hl',hc,hs⟩
    exact ⟨actual_emitted_inputWF M HV r m rp I O W hD hO hI',hl.mpr hl',hr.mpr ⟨hc,hs⟩⟩

theorem substEnv (M : Model) (I W : M.Str) :
    subSEnv M (push W (fun _=>I)) (fun i=>if i=0 then 1 else 0)=strEnv I W := by
  funext i
  by_cases h:i=0 <;> simp [subSEnv,push,strEnv,h]

theorem emitted_vectorOnly_iff (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O)
    (hI : Eval M (numEnv r m) (strEnv I I) inputWellFormed) :
    Holds M (numEnv rp (outRowsM M r m)) (fun _=>O) vectorOnly ↔
      Holds M (numEnv r m) (fun _=>I) vectorOnly := by
  let ne:=numEnv r m
  let np:=numEnv rp (outRowsM M r m)
  rw [←rectOnly_iff_vectorOnly M HV ne (fun _=>I)]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M np (push W (fun _=>O)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hW
    rw [eval_subBound,substEnv M O W] at hW
    refine ⟨W,?_⟩
    change Eval M ne (push W (fun _=>I)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rectSpec)
    rw [eval_subBound,substEnv M I W]
    exact (emitted_vectorSpec_iff M HV r m rp I O W hD hO
      ((input_independent M ne I I W).mp hI)).mp hW
  · rintro ⟨W,hW⟩
    change Eval M ne (push W (fun _=>I)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rectSpec) at hW
    rw [eval_subBound,substEnv M I W] at hW
    refine ⟨W,?_⟩
    change Eval M np (push W (fun _=>O)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
    rw [eval_subBound,substEnv M O W]
    exact (emitted_vectorSpec_iff M HV r m rp I O W hD hO
      ((input_independent M ne I I W).mp hI)).mpr hW

theorem emitted_sparseRankOnly_iff (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O)
    (hI : Eval M (numEnv r m) (strEnv I I) inputWellFormed)
    (hwidth : Eval M (numEnv r m) (strEnv I I) rowWidth) :
    Holds M (numEnv rp (outRowsM M r m)) (fun _=>O) sparseRankOnly ↔
      Holds M (numEnv r m) (fun _=>I) vectorOnly := by
  let np:=numEnv rp (outRowsM M r m)
  let ne:=numEnv r m
  have hwidth' (W : M.Str) : Eval M ne (strEnv I W) rowWidth := by
    -- The antecedent reads only input string zero.
    have h : Eval M ne (strEnv I I) sparseInput ↔ Eval M ne (strEnv I W) sparseInput :=
      sparseInput_independent M ne I I W
    -- Use direct literal semantics of the row-width formula.
    rw [rowWidth_semantics] at hwidth ⊢
    exact hwidth
  have hsparse (W : M.Str) : Eval M np (strEnv O W) sparseInput :=
    actual_emitted_sparseInput M HV r m rp I O W hD hO (hwidth' W)
  rw [sparseRankOnly_iff_sparseVectorOnly M HV np (fun _=>O)]
  rw [←emitted_vectorOnly_iff M HV r m rp I O hD hO hI]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M np (push W (fun _=>O)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec) at hW
    refine ⟨W,?_⟩
    change Eval M np (push W (fun _=>O)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
    rw [eval_subBound,substEnv M O W] at hW ⊢
    exact hW.2
  · rintro ⟨W,hW⟩
    change Eval M np (push W (fun _=>O)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hW
    refine ⟨W,?_⟩
    change Eval M np (push W (fun _=>O)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec)
    rw [eval_subBound,substEnv M O W] at hW ⊢
    exact ⟨hsparse W,hW⟩

/-- Actual uniform existence of the output dimension and emitted word,
actual literal input legality + sparse incidence, and exact all-model
point equivalence. -/
theorem uniform_emitted_sparse_reduction (M : Model) (HV : Satisfies M V0.Axiom)
    (r m : M.Num) (I : M.Str)
    (hI : Eval M (numEnv r m) (strEnv I I) inputWellFormed)
    (hwidth : Eval M (numEnv r m) (strEnv I I) rowWidth) :
    ∃ rp O,suc M rp=rectAreaM M r m ∧ EmittedWord M r m I O ∧
      Eval M (numEnv rp (outRowsM M r m)) (strEnv O O) inputWellFormed ∧
      Eval M (numEnv rp (outRowsM M r m)) (strEnv O O) sparseInput ∧
      (Holds M (numEnv rp (outRowsM M r m)) (fun _=>O) sparseRankOnly ↔
        Holds M (numEnv r m) (fun _=>I) vectorOnly) := by
  obtain ⟨rp,hD⟩:=emitted_dimensions M HV (fun _=>I) r m
  obtain ⟨O,hO⟩:=emitWord_exists M HV (numEnv r m) (fun _=>I)
  change EmittedWord M r m I O at hO
  have hI' : Eval M (numEnv r m) (strEnv I O) inputWellFormed :=
    (input_independent M (numEnv r m) I I O).mp hI
  have hw' : Eval M (numEnv r m) (strEnv I O) rowWidth := by
    rw [rowWidth_semantics] at hwidth ⊢
    exact hwidth
  exact ⟨rp,O,hD,hO,actual_emitted_inputWF M HV r m rp I O O hD hO hI',
    actual_emitted_sparseInput M HV r m rp I O O hD hO hw',
    emitted_sparseRankOnly_iff M HV r m rp I O hD hO hI hwidth⟩
end ATG.PaperIVBalanced1082
