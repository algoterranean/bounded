import FinalBudget2471
import SevenFiveAccepted2455

/-! All seven manuscript headline statements, with the precise published
hypotheses and actual native machine implementation. No additional
implementation or model-existence hypotheses are introduced. -/
namespace ATG.SevenAcceptance2471
open ATG.SevenNativeTheory2423 ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity PaperI.OrdinaryVerifier
open ATG.PaperII.FormedStrictCook2454 ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.C2438
open PaperI.Seven.ArchivedWeakFamily2441
open ATG.PaperII.BatchPhysical2451 ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchRuntime2449 (legalGenerator)
open ATG.PaperII.BatchRegion2460
open BatchRuntime2443 (nativeChecker concretePack)
open BatchModel (BRCP GlobalSafety)
open PCMEnum (Routine)

theorem I1 (premise : PCM V FP PS H PC ∨ IOUS V FP H)
    (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) :=
  ATG.SevenAcceptance2455.I1 premise p

theorem I2 (hne : PneqNP) (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith PVPlusExtra BinaryTDec ∧
      ¬ProvableWith PVPlusExtra (.not BinaryTDec) :=
  ATG.SevenAcceptance2455.I2 hne premise

theorem U1 (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    ¬ProvableWith PVPlusExtra (.not BinaryTDec) :=
  ATG.SevenAcceptance2455.U1 premise

theorem I3 (hne:PneqNP)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H):
    ¬ProvableWith S2PlusExtra BinaryTDec ∧
      ¬ProvableWith S2PlusExtra (.not BinaryTDec):=by
  obtain ⟨n,M,C,e,C',e',hb,hm⟩:=actual_body_closed r
  exact I3_body_only M r br safe C e C' e' hb hm hne

theorem U2 (r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H):
    ¬ProvableWith S2PlusExtra (.not BinaryTDec):=by
  obtain ⟨n,M,C,e,C',e',hb,hm⟩:=actual_body_closed r
  exact U2_body_only M r br safe C e C' e' hb hm

theorem I4 (hne : PneqNP) (io : IOUS V FP H)
    (hnpc : ATG.C2430.ConventionalNPCoNP) :
    ¬ProvableWith T2PlusExtra BinaryTDec ∧
      ¬ProvableWith T2PlusExtra (.not BinaryTDec) :=
  ATG.SevenAcceptance2455.I4 hne io hnpc

theorem U3 (io : IOUS V FP H) (hnpc : ATG.C2430.ConventionalNPCoNP) :
    ¬ProvableWith T2PlusExtra (.not BinaryTDec) :=
  ATG.SevenAcceptance2455.U3 io hnpc

theorem I3_bare (hne:PneqNP)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H):
    ¬ProvableWith ATG.SevenAcceptance2447.BareS2Extra BinaryTDec ∧
      ¬ProvableWith ATG.SevenAcceptance2447.BareS2Extra (.not BinaryTDec):=
  ⟨fun h=>(I3 hne r br safe).1 (actual_inclusion ATG.SevenAcceptance2447.bareS2Extra_in_plus h),
   fun h=>(I3 hne r br safe).2 (actual_inclusion ATG.SevenAcceptance2447.bareS2Extra_in_plus h)⟩

theorem U2_bare (r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H):
    ¬ProvableWith ATG.SevenAcceptance2447.BareS2Extra (.not BinaryTDec):=
  fun h=>U2 r br safe (actual_inclusion ATG.SevenAcceptance2447.bareS2Extra_in_plus h)

#print axioms I1
#print axioms I2
#print axioms I3
#print axioms I4
#print axioms U1
#print axioms U2
#print axioms U3
#print axioms I3_bare
#print axioms U2_bare
end ATG.SevenAcceptance2471
