import PaperIVLocalContrast1081

/-! The same compact syntax is true in both actual binary models; therefore
even the true-universal bounded formed PV envelope cannot infer the flat
field sentence from this symbolic descriptor totality. This is a semantic
bridge, not a claim here that the binary descriptor totality has a formed
PV syntactic proof. -/
namespace ATG.PaperIVLocal1081
open ATG.PaperIVLocal1080
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge
open ATG.BinaryPVCompositional ATG.BinaryPVInheritedInduction
open PaperI.SparseUniversal1075
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings
noncomputable section

def SymbolicBinary : Form 0 := closed SymbolicSentence

theorem symbolic_binary_standard : BinaryPVFOL.Holds standardStructure Fin.elim0 SymbolicBinary := by
  apply (compile_exact standardBridge _ _ _ _).mpr
  intro _
  exact std_satisfies_V0 _ (.compOf _ _) _ _

theorem symbolic_binary_cut : BinaryPVFOL.Holds cutStructure Fin.elim0 SymbolicBinary := by
  apply (compile_exact concreteBridge _ _ _ _).mpr
  intro _
  exact canonicalCut_satisfies_V0 _ (.compOf _ _) _ _

theorem symbolic_to_flat_rich_nonproof :
    ¬ RichProvable (.imp SymbolicBinary FieldBinary) := by
  intro h
  exact field_binary_cut ((rich_cut _ h) symbolic_binary_cut)

theorem symbolic_to_flat_extended_nonproof :
    ¬ ExtendedProvable (.imp SymbolicBinary FieldBinary) := by
  rintro ⟨Γ,hΓ,h⟩
  exact symbolic_to_flat_rich_nonproof ⟨Γ,fun q hq=>Or.inl (hΓ q hq),h⟩

#print axioms symbolic_binary_standard
#print axioms symbolic_binary_cut
#print axioms symbolic_to_flat_rich_nonproof
#print axioms symbolic_to_flat_extended_nonproof
end
end ATG.PaperIVLocal1081
