import PaperIVLocal1079FieldSentence
import PaperIVLocal1079FactorComplete
import PaperISparseUniversal1075

/-! Literal one-sorted formed binary PV compilation of the actual 1079
normalized geometric point sentences. Numeric quantifiers range over the
binary lengths of genuine words, string quantifiers over all genuine
canonical binary words. Neither root nor coefficient record is replaced
by a new standard-equivalent surrogate. The universal factor-record
quantifier is likewise compiled literally. -/
namespace ATG.PaperIVLocal1080
open ATG.PaperIVLocal1079
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge
open ATG.BinaryPVCompositional ATG.BinaryPVInheritedInduction
open PaperI.SparseUniversal1075
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def GeoBinary : Form 0 := closed GeoSentence
def FieldBinary : Form 0 := closed FieldSentence

theorem geo_binary_standard : Holds standardStructure Fin.elim0 GeoBinary := by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact std_geo_sentence _ _

theorem geo_binary_cut : ¬ Holds cutStructure Fin.elim0 GeoBinary := by
  intro h
  exact cut_geo_false _ _ ((compile_exact concreteBridge _ _ _ _).mp h)

theorem field_binary_standard : Holds standardStructure Fin.elim0 FieldBinary := by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact std_field_sentence _ _

theorem field_binary_cut : ¬ Holds cutStructure Fin.elim0 FieldBinary := by
  intro h
  exact cut_field_false _ _ ((compile_exact concreteBridge _ _ _ _).mp h)

theorem GeoBinary_PV1_independent :
    ¬ ExtendedProvable GeoBinary ∧ ¬ ExtendedProvable (.not GeoBinary) :=
  extended_independent _ geo_binary_standard geo_binary_cut

theorem FieldBinary_PV1_independent :
    ¬ ExtendedProvable FieldBinary ∧ ¬ ExtendedProvable (.not FieldBinary) :=
  extended_independent _ field_binary_standard field_binary_cut

theorem GeoBinary_true_universal_independent :
    ¬ RichProvable GeoBinary ∧ ¬ RichProvable (.not GeoBinary) :=
  rich_independent _ geo_binary_standard geo_binary_cut

theorem FieldBinary_true_universal_independent :
    ¬ RichProvable FieldBinary ∧ ¬ RichProvable (.not FieldBinary) :=
  rich_independent _ field_binary_standard field_binary_cut

#print axioms geo_binary_standard
#print axioms geo_binary_cut
#print axioms field_binary_standard
#print axioms field_binary_cut
#print axioms GeoBinary_PV1_independent
#print axioms FieldBinary_PV1_independent
#print axioms GeoBinary_true_universal_independent
#print axioms FieldBinary_true_universal_independent
end
end ATG.PaperIVLocal1080
