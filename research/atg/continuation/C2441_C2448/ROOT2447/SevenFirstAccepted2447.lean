import NativeI1Final2441
import PaperIIExactPCM2442
import SevenCommonTheory2447

/-! Acceptance file for I1, I2 and U1. All three literal target proof
types are written explicitly, with only the published hypotheses.
Run this module after the actual historical PCM and terminal dependencies
have been successfully kernel-replayed. -/
namespace ATG.SevenAcceptance2447
open ATG.SevenNativeTheory2423 ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.PaperII.ExactSourceTransfer2434 ATG.PaperII.ExactPCM2442
open ATG.PaperII ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity PaperI.OrdinaryVerifier
open PaperI.Seven.ArchivedWeakFamily2441 PaperI.Seven.NativeI1Final2441

theorem I1 (premise : PCM V FP PS H PC ∨ IOUS V FP H)
    (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) :=
  I1_all_archived premise p

theorem U1 (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith PVPlusExtra (.not BinaryTDec) := by
  intro h
  exact (premise.elim U1_pcm U1_ious) ((pv_proof_iff _).mpr h)

theorem I2 (hne : PneqNP) (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith PVPlusExtra BinaryTDec ∧
      ¬ProvableWith PVPlusExtra (.not BinaryTDec) :=
  ⟨negative_PV hne,U1 premise⟩

theorem U1_bare (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith BarePVExtra (.not BinaryTDec) :=
  fun h=>U1 premise (actual_inclusion barePVExtra_in_plus h)

theorem I2_bare (hne : PneqNP) (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith BarePVExtra BinaryTDec ∧
      ¬ProvableWith BarePVExtra (.not BinaryTDec) :=
  ⟨fun h=>negative_PV hne (actual_inclusion barePVExtra_in_plus h),
    U1_bare premise⟩

#print axioms I1
#print axioms I2
#print axioms U1
#print axioms I2_bare
#print axioms U1_bare
end ATG.SevenAcceptance2447
