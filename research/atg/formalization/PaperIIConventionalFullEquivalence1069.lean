import PaperIIReverseActual1069
import PaperIILiteralStdEquivalence1068
/-! Exact standard equivalence of the actual conventional P=NP
proposition and the identical formed SAT sentence used in the
conditional independence result. Both machine simulation directions,
all clock witnesses, and the conventional NP-completeness theorem
have now been checked. No additional complexity hypothesis. -/
set_option maxHeartbeats 750000
namespace ATG.PaperII.ConventionalFullEquivalence1069
open PNP.Complexity
open StandardNativeDecision ConventionalNative1068 ReverseActual1069 LiteralStdEquivalence1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVTextbookTheory
open ATG.GrammarVPVTextbookLK2 ATG.GrammarVPVUniversalSourceLK
open LiteralNativeSentence
noncomputable section

theorem conventional_PeqNP_iff_native : PeqNP↔NativeClockedSAT:=by
  constructor
  · exact conventional_PeqNP_implies_nativeClocked
  · intro hn
    by_contra hne
    exact conventional_PneqNP_implies_no_native_clocked hne hn

theorem conventional_PneqNP_iff_no_native : PneqNP↔¬NativeClockedSAT:=by
  exact not_congr conventional_PeqNP_iff_native

theorem conventional_PeqNP_iff_literal (N:NativeNames):
    PeqNP↔cnSat Std (fun j=>Fin.elim0 j) (literalTotal N):=
  conventional_PeqNP_iff_native.trans (std_literal_iff_native N).symm

theorem conventional_PneqNP_iff_not_literal (N:NativeNames):
    PneqNP↔cnSat Std (fun j=>Fin.elim0 j) (.neg (literalTotal N)):=by
  rw [cn_neg]
  exact not_congr (conventional_PeqNP_iff_literal N)

#print axioms conventional_PeqNP_iff_native
#print axioms conventional_PneqNP_iff_no_native
#print axioms conventional_PeqNP_iff_literal
#print axioms conventional_PneqNP_iff_not_literal
end
end ATG.PaperII.ConventionalFullEquivalence1069
