import PaperIIAliasTrueOpen2426
import PaperIISevenTrueOpen2418

/-! End-to-end native I2/U1 corollaries for the actual alias derivation
calculus. The proof transport is checked independently; final replay
also requires the full historical PCM source-model assembly. -/
namespace ATG.PaperII.AliasNativeI2U12426
open ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.PaperII.BinarySharpSAT1071 ATG.PaperII.SevenTrueOpen2418
open ATG.PaperII.RealizedOpen2418 ATG.PaperII.SemanticNames2426
open ATG.PaperII.AliasSubstitution2426 ATG.PaperII.AliasTrueOpen2426
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity
noncomputable section

theorem old_alias_derivation_in_native (L : AliasLanguage) (p : Form 0)
    (h : aProvable (mixed L) SharpExtra (embedOldForm L p)) :
    TrueSharpProvable p :=
  old_provable_translate L SharpExtra p h

theorem U1_alias_pcm_actual (L : AliasLanguage) (pcm : PCM V FP PS H PC) :
    ¬ aProvable (mixed L) SharpExtra (embedOldForm L (.not BinaryTDec)) :=
  fun h => U1_pcm pcm (old_alias_derivation_in_native L _ h)

theorem U1_alias_ious_actual (L : AliasLanguage) (io : IOUS V FP H) :
    ¬ aProvable (mixed L) SharpExtra (embedOldForm L (.not BinaryTDec)) :=
  fun h => U1_ious io (old_alias_derivation_in_native L _ h)

theorem I2_alias_pcm_actual (L : AliasLanguage) (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ aProvable (mixed L) SharpExtra (embedOldForm L BinaryTDec) ∧
    ¬ aProvable (mixed L) SharpExtra (embedOldForm L (.not BinaryTDec)) :=
  ⟨fun h => (I2_pcm pcm hne).1 (old_alias_derivation_in_native L _ h), U1_alias_pcm_actual L pcm⟩

theorem I2_alias_ious_actual (L : AliasLanguage) (io : IOUS V FP H) (hne : PneqNP) :
    ¬ aProvable (mixed L) SharpExtra (embedOldForm L BinaryTDec) ∧
    ¬ aProvable (mixed L) SharpExtra (embedOldForm L (.not BinaryTDec)) :=
  ⟨fun h => (I2_ious io hne).1 (old_alias_derivation_in_native L _ h), U1_alias_ious_actual L io⟩

/-- All extensional names of actual formed functions at once. -/
theorem U1_all_realized (pcm : PCM V FP PS H PC) :
    ¬ aProvable (mixed allRealized) SharpExtra (embedOldForm allRealized (.not BinaryTDec)) :=
  U1_alias_pcm_actual allRealized pcm

theorem I2_all_realized (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ aProvable (mixed allRealized) SharpExtra (embedOldForm allRealized BinaryTDec) ∧
    ¬ aProvable (mixed allRealized) SharpExtra (embedOldForm allRealized (.not BinaryTDec)) :=
  I2_alias_pcm_actual allRealized pcm hne

#print axioms old_alias_derivation_in_native
#print axioms U1_alias_pcm_actual
#print axioms U1_alias_ious_actual
#print axioms I2_alias_pcm_actual
#print axioms I2_alias_ious_actual
#print axioms U1_all_realized
#print axioms I2_all_realized
end
end ATG.PaperII.AliasNativeI2U12426
