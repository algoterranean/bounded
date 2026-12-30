import NativeI1Final2441
import PaperIIOrdinaryTV0Standard1070

/-! The separate old-language analogue stated in I2, including the
verified true old bounded-matrix extension, not just bare TV0. -/
namespace ATG.SevenAcceptance2447
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.MonotoneTV0
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.ActualPCMModel1070 ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.OrdinaryTV0Standard1070 ATG.GrammarVPVSorted
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PaperI.OrdinaryVerifier PNP.Complexity
open PaperI.Seven.NativeOldTruth2425 PaperI.Seven.NativeSourceTruth2433
open PaperI.Seven.NativeTypedAssembly2441 PaperI.Seven.NativeI1Final2441
noncomputable section

theorem old_augmented_negative (hne : PneqNP) :
    ¬Provable (OldTruthExtension TV0Axiom) OrdinaryTDecFormula := by
  let n : NEnv stdCanonical := fun _=>stdCanonical.zero
  let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
  exact countermodel_nonproof stdCanonical std_augmented_TV0 n s
    (standard_old_ordinary_false hne n s)

theorem old_augmented_positive (pcm : PCM V FP PS H PC) :
    ¬Provable (OldTruthExtension TV0Axiom) (.not OrdinaryTDecFormula) := by
  obtain ⟨P,cl,hg,ht,_⟩:=actual_pcm_model pcm
  let M:=oldModel P.U P.g cl
  let n : NEnv M:=fun _=>M.zero
  let s : SEnv M:=fun _=>defaultCar P.U P.g cl .str
  exact countermodel_nonproof M (old_source_augmentedTV0 P.U P.g cl) n s
    (fun hneg=>hneg (typed_literal_from_names P.U P.g cl hg (actual_rank_names P.U P.g hg) ht n s))

theorem old_augmented_independence (hne : PneqNP) (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬Provable (OldTruthExtension TV0Axiom) OrdinaryTDecFormula ∧
    ¬Provable (OldTruthExtension TV0Axiom) (.not OrdinaryTDecFormula) :=
  ⟨old_augmented_negative hne,old_augmented_positive
    (premise.elim id PCMIOUSActual1068.actual_ious_implies_pcm)⟩

#print axioms old_augmented_negative
#print axioms old_augmented_positive
#print axioms old_augmented_independence
end
end ATG.SevenAcceptance2447
