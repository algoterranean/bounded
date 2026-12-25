import PaperIIBinaryPCMSAT1071
import PaperIIBinaryCNMul1071
import PaperIIBinaryCNNotationFinal1071
import PaperIIBinarySourceInduction1071
import PaperIIBinarySourceSharp1071
import PaperIIPCMIOUSActual1068

namespace ATG.PaperII.BinarySATFinal1071
open BinaryPCMSAT1071 BinaryCNCompiler1071 BinarySharpSAT1071
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PNP.Complexity
noncomputable section

theorem actual_mul : MulCompiler := ⟨BinaryCNMul1071.mulCode, BinaryCNMul1071.mul_rep⟩

theorem actual_notation : NotationCompiler := by
  intro n g h0 h1 b G H0 H1 B gr h0r h1r br
  exact ⟨BinaryCNNotationCore1071.notationCode G H0 H1 B,
    BinaryCNNotationFinal1071.notation_rep g h0 h1 b G H0 H1 B gr h0r h1r br⟩

theorem actual_pind : SourcePIND := by
  intro U g cl C n p x
  exact BinarySourceInduction1071.source_pind U g C p x

theorem actual_sharp : SourceSharpIND := by
  intro U g cl C n p hp x
  exact BinarySourceSharp1071.source_sharp_IND U g C p hp x

theorem binary_independent_from_PneqNP_PCM (pcm:PCM V FP PS H PC)(hne:PneqNP):
    ¬SharpProvable BinaryTDec ∧ ¬SharpProvable (.not BinaryTDec) :=
  binary_from_actual_PCM_source pcm hne actual_mul actual_notation actual_pind actual_sharp

theorem binary_independent_from_PneqNP_IOUS (io:IOUS V FP H)(hne:PneqNP):
    ¬SharpProvable BinaryTDec ∧ ¬SharpProvable (.not BinaryTDec) :=
  binary_independent_from_PneqNP_PCM (PCMIOUSActual1068.actual_ious_implies_pcm io) hne

#print axioms actual_mul
#print axioms actual_notation
#print axioms actual_pind
#print axioms actual_sharp
#print axioms binary_independent_from_PneqNP_PCM
#print axioms binary_independent_from_PneqNP_IOUS
end
end ATG.PaperII.BinarySATFinal1071
