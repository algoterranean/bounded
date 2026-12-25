import PaperIIBinaryPrintedAxioms1072
import PaperIIBinarySATFinal1071

/-! Direct checked transfer of Paper II's conditional binary SAT
independence to the smaller explicitly normalized Jeřábek source axiom
presentation. No reverse conservativity assertion is used. -/
namespace ATG.PaperII.BinaryPrintedFinal1072
open BinaryPrintedAxioms1072 BinarySharpSAT1071 BinarySATFinal1071
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open ATG.BinaryPVFOL PNP.Complexity
noncomputable section

theorem printed_sat_independent_from_PneqNP_PCM (pcm:PCM V FP PS H PC)(hne:PneqNP):
    ¬PrintedProvable BinaryTDec ∧ ¬PrintedProvable (.not BinaryTDec):=by
  have h:=binary_independent_from_PneqNP_PCM pcm hne
  exact ⟨fun p=>h.1 (printed_to_sharp _ p),fun p=>h.2 (printed_to_sharp _ p)⟩

theorem printed_sat_independent_from_PneqNP_IOUS (io:IOUS V FP H)(hne:PneqNP):
    ¬PrintedProvable BinaryTDec ∧ ¬PrintedProvable (.not BinaryTDec):=by
  have h:=binary_independent_from_PneqNP_IOUS io hne
  exact ⟨fun p=>h.1 (printed_to_sharp _ p),fun p=>h.2 (printed_to_sharp _ p)⟩

#print axioms printed_sat_independent_from_PneqNP_PCM
#print axioms printed_sat_independent_from_PneqNP_IOUS
end
end ATG.PaperII.BinaryPrintedFinal1072
