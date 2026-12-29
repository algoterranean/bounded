import ConventionalT2Assembly2446
import PaperIIForwardActual2442
import OrdinaryNPCoNP2447
namespace ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.C2438 ATG.SevenNativeTheory2423
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.ForwardActual2442 ATG.PaperII.SourceOldBinding1069
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open PaperI.OrdinaryVerifier PNP.Complexity
noncomputable section

/-- Both directions checked independently: formed predicates and
    ordinary self-delimiting polynomial verifier languages coincide. -/
theorem actual_tuple_compiler : TupleVerifierCompiler :=
  ⟨formed_to_ordinary_sound,tuple_complete⟩

/-- Literal verifier closure under ordinary NP=coNP: no compiler
    or truth/elementarity assertion is an additional premise. -/
theorem actual_verifier_closure (h:ActualNPCoNP) : BoundedVerifierClosure :=
  verifier_closure_of_actual_NPcoNP h formed_to_ordinary_sound

theorem actual_T2_model_from_NPcoNP (h:ActualNPCoNP)
    (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl)):
    Models (sourceBinary U g cl) T2PlusExtra :=
  source_T2_model U g cl hstrict (actual_verifier_closure h)

theorem U3_actual_NPcoNP_source (h:ActualNPCoNP)
    (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_from_actual_source U g cl hstrict (actual_verifier_closure h) hterm

theorem I4_actual_NPcoNP_source (h:ActualNPCoNP)
    (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_conventional_from_NPcoNP_source U g cl hstrict h formed_to_ordinary_sound hterm hne

theorem conventional_verifier_closure (h:ConventionalNPCoNP):BoundedVerifierClosure :=
  actual_verifier_closure (conventional_NPCoNP_iff.mp h)

theorem U3_conventional_NPcoNP_source (h:ConventionalNPCoNP)
    (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_actual_NPcoNP_source (conventional_NPCoNP_iff.mp h) U g cl hstrict hterm

theorem I4_conventional_NPcoNP_source (h:ConventionalNPCoNP)
    (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_actual_NPcoNP_source (conventional_NPCoNP_iff.mp h) U g cl hstrict hterm hne

#print axioms conventional_verifier_closure
#print axioms U3_conventional_NPcoNP_source
#print axioms I4_conventional_NPcoNP_source
#print axioms actual_tuple_compiler
#print axioms actual_verifier_closure
#print axioms actual_T2_model_from_NPcoNP
#print axioms U3_actual_NPcoNP_source
#print axioms I4_actual_NPcoNP_source
end
end ATG.PaperII.NativeT2Assembly2446
