import ConventionalT2Assembly2446
import IOUSStrictCook2446
namespace ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.SevenNativeTheory2423
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.IOUSStrictCook2421 ATG.PaperII.SourceOldBinding1069
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.DynamicLCC
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open PaperI.OrdinaryVerifier PNP.Complexity
noncomputable section

/-- Actual strict query compilation, not a target satisfiability or
    arbitrary elementarity assumption. -/
def SourceStrictCompiler (U:Large Bits)(g:Nat→Routine):Prop :=
    ∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1))
      (r:Fin n→Bits→Nat),(∀ j,BRep U g (r j))→Nonempty (StrictCook U g t p r)

def SourceAmbient (U:Large Bits)(g:Nat→Routine):Prop :=
  ∀ F:Bits→Bits,Represented U g F→
    (HullSAT U g F↔U.mem (fun x=>∃ a:Bits,rawV (F x) a=true))

theorem strict_from_native_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hambient:SourceAmbient U g)(cook:SourceStrictCompiler U g):
    StrictAgreement U g (sourceClosed U g cl) := by
  intro n t p
  exact strict_coord_of_cook U g (sourceClosed U g cl) hambient t p (cook t p)

theorem U3_from_compiled_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hambient:SourceAmbient U g)(cook:SourceStrictCompiler U g)
    (h:ActualNPCoNP)(forward:∀ {n:Nat}(P:Args n→Prop),FormedNP P→TupleNP P)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_from_NPcoNP_source U g cl (strict_from_native_source U g cl hambient cook) h forward hterm

theorem I4_from_compiled_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hambient:SourceAmbient U g)(cook:SourceStrictCompiler U g)
    (h:ActualNPCoNP)(forward:∀ {n:Nat}(P:Args n→Prop),FormedNP P→TupleNP P)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_conventional_from_NPcoNP_source U g cl (strict_from_native_source U g cl hambient cook) h forward hterm hne

#print axioms strict_from_native_source
#print axioms U3_from_compiled_source
#print axioms I4_from_compiled_source
end
end ATG.PaperII.NativeT2Assembly2446
