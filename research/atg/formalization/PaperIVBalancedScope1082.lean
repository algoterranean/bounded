import PaperIVBalancedSolver1082

/-! Scope control: unrestricted legal sparse feasibility totality is
FALSE, even with a single coordinate and one monomial. The new closed
equivalence is a compiler theorem, not an independence claim about
an unrestricted true feasibility statement. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.NativeFormula ATGPaperIIIModEntail
open PaperIVBalanced1081 PaperIVBalanced1080 PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 SparsePLSPoint

def badSystem : System (Fin 1) 1 :=
  fun _ j=>if j=0 then some (0,0) else none

theorem badSystem_no_normalized (z : Fin 1→Bool) (hz : z 0=true) :
    ¬SourcePoint badSystem z := by
  intro h
  have he:=h.1 0
  simp [srcValue,eval3,badSystem,qvalue,hz,addF,mulF] at he

theorem badSystem_width : ThreeWidth badSystem := by
  intro k a b c d h ha hb hc hd
  exact h.1 (Fin.ext (by have h1:=a.isLt; have h2:=b.isLt; omega))

theorem badSystem_degree : ThreeDegree badSystem := by
  intro i a b c d h ha hb hc hd
  exact h.1 (Fin.ext (by have h1:=a.isLt; have h2:=b.isLt; omega))

theorem badSystem_literal_no_vector :
    ¬Holds stdCanonical (numEnv stdCanonical.zero stdCanonical.one) (fun _=>canonWord (coefficientWord badSystem)) vectorOnly := by
  let I:=canonWord (coefficientWord badSystem)
  let ne : NEnv stdCanonical:=numEnv stdCanonical.zero stdCanonical.one
  rintro ⟨Z,hZ⟩
  change Eval stdCanonical ne (push Z (fun _=>I))
    (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hZ
  rw [eval_subBound,substEnv stdCanonical I Z] at hZ
  have hvl : VLayout stdCanonical stdCanonical.zero Z := (vectorLayout_semantics _ _ _).mp hZ.2.1
  have hword:=actual_vector_word Z hvl
  have hrow:=hZ.2.2
  rw [std_absoluteness] at hrow
  have hN : stdInclusion.nImage ne=env 0 1:=rfl
  have hS : stdInclusion.sImage (strEnv I Z)=
      strings (coefficientWord badSystem) (vectorWord (readFirst (d:=1) Z)) := by
    funext i; by_cases h:i=0 <;>
      simp [stdInclusion,InitialEmbedding.sImage,I,strEnv,strings,h,canonWord,
        trim_of_canon _ (coefficientWord_canon badSystem),hword]
  change Eval stdModel (stdInclusion.nImage ne) _ (rowChecks false) at hrow
  rw [hN,hS] at hrow
  have hs:=(checks_std badSystem (readFirst Z)).mp hrow
  have hchart : readFirst (d:=1) Z 0=true := hvl.2.2
  exact badSystem_no_normalized _ hchart ⟨hs,⟨0,hchart⟩⟩

theorem unrestricted_width_totality_false (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Holds stdCanonical n s WidthTotalClosed := by
  intro h
  have ht:=(widthTotalClosed_semantics stdCanonical n s).mp h stdCanonical.zero stdCanonical.one (canonWord (coefficientWord badSystem))
  let I:=canonWord (coefficientWord badSystem)
  have hsp:=sparseInput_stdCanonical badSystem I badSystem_width badSystem_degree
  have hi : Eval stdCanonical (numEnv stdCanonical.zero stdCanonical.one) (strEnv I I) inputWellFormed := by
    rw [std_absoluteness]
    have hN : stdInclusion.nImage (numEnv stdCanonical.zero stdCanonical.one)=env 0 1:=rfl
    have hS : stdInclusion.sImage (strEnv I I)=strings (coefficientWord badSystem) (coefficientWord badSystem) := by
      funext i; by_cases h:i=0 <;>
        simp [stdInclusion,InitialEmbedding.sImage,I,strEnv,strings,h,canonWord,
          trim_of_canon _ (coefficientWord_canon badSystem)]
    rw [hN,hS]
    exact inputWellFormed_std badSystem _
  exact badSystem_literal_no_vector (ht ⟨hi,hsp.1⟩)

theorem unrestricted_sparse_totality_false (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Holds stdCanonical n s SparseRankTotalClosed :=
  fun h=>unrestricted_width_totality_false n s ((totality_equivalence stdCanonical std_satisfies_V0 n s).mpr h)

end ATG.PaperIVBalanced1082
