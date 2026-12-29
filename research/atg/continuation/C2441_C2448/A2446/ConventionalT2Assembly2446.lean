import NativeT2Assembly2446
import PaperIIExactNegative2442
namespace ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.SevenNativeTheory2423
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.ExactNegative2442
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.SourceOldBinding1069 PaperI.OrdinaryVerifier PNP.Complexity
noncomputable section
theorem I4_conventional_from_NPcoNP_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (h:ActualNPCoNP)(forward:∀ {n:Nat}(P:Args n→Prop),FormedNP P→TupleNP P)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_from_NPcoNP_source U g cl hstrict h forward hterm (standard_Dbin_false hne)
#print axioms I4_conventional_from_NPcoNP_source
end
end ATG.PaperII.NativeT2Assembly2446
