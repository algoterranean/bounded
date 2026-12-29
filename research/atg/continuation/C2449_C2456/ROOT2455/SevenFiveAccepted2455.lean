import SevenFirstAccepted2447
import OldAugmentedAccepted2447
import ExactI4U32454

namespace ATG.SevenAcceptance2455
open ATG.SevenNativeTheory2423 ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity PaperI.OrdinaryVerifier
open ATG.PaperII.FormedStrictCook2454 ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.C2438
open PaperI.Seven.ArchivedWeakFamily2441

theorem I1 (premise : PCM V FP PS H PC ∨ IOUS V FP H)
    (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) :=
  ATG.SevenAcceptance2447.I1 premise p

theorem I2 (hne : PneqNP) (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith PVPlusExtra BinaryTDec ∧
      ¬ProvableWith PVPlusExtra (.not BinaryTDec) :=
  ATG.SevenAcceptance2447.I2 hne premise

theorem U1 (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith PVPlusExtra (.not BinaryTDec) :=
  ATG.SevenAcceptance2447.U1 premise

theorem U3 (io : IOUS V FP H) (hnpc : ATG.C2430.ConventionalNPCoNP) :
    ¬ProvableWith T2PlusExtra (.not BinaryTDec) :=
  ATG.PaperII.FormedStrictCook2454.U3 io hnpc

theorem I4 (hne : PneqNP) (io : IOUS V FP H) (hnpc : ATG.C2430.ConventionalNPCoNP) :
    ¬ProvableWith T2PlusExtra BinaryTDec ∧
      ¬ProvableWith T2PlusExtra (.not BinaryTDec) :=
  ATG.PaperII.FormedStrictCook2454.I4 io hnpc hne

theorem U3_bare (io : IOUS V FP H) (hnpc : ATG.C2430.ConventionalNPCoNP) :
    ¬ProvableWith ATG.SevenAcceptance2447.BareT2Extra (.not BinaryTDec) :=
  fun h => U3 io hnpc (actual_inclusion ATG.SevenAcceptance2447.bareT2Extra_in_plus h)

theorem I4_bare (hne : PneqNP) (io : IOUS V FP H) (hnpc : ATG.C2430.ConventionalNPCoNP) :
    ¬ProvableWith ATG.SevenAcceptance2447.BareT2Extra BinaryTDec ∧
      ¬ProvableWith ATG.SevenAcceptance2447.BareT2Extra (.not BinaryTDec) :=
  ⟨fun h=>(I4 hne io hnpc).1 (actual_inclusion ATG.SevenAcceptance2447.bareT2Extra_in_plus h),
    U3_bare io hnpc⟩

#print axioms I4_bare
#print axioms U3_bare
#print axioms I1
#print axioms I2
#print axioms I4
#print axioms U1
#print axioms U3
end ATG.SevenAcceptance2455
