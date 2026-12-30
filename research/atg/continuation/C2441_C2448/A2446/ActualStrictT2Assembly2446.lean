import ActualNPcoNP2446
import StrictT2Assembly2446
namespace ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.C2438 ATG.SevenNativeTheory2423
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.IOUSStrictCook2421 ATG.PaperII.SourceOldBinding1069
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open PaperI.OrdinaryVerifier PNP.Complexity
noncomputable section

theorem U3_ordinary_compiled_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hambient:SourceAmbient U g)(cook:SourceStrictCompiler U g)
    (h:ConventionalNPCoNP)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_conventional_NPcoNP_source h U g cl (strict_from_native_source U g cl hambient cook) hterm

theorem I4_ordinary_compiled_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hambient:SourceAmbient U g)(cook:SourceStrictCompiler U g)
    (h:ConventionalNPCoNP)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_conventional_NPcoNP_source h U g cl (strict_from_native_source U g cl hambient cook) hterm hne

#print axioms U3_ordinary_compiled_source
#print axioms I4_ordinary_compiled_source
end
end ATG.PaperII.NativeT2Assembly2446
