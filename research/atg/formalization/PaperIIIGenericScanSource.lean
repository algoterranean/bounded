import PaperIIIGenericScanGrant
import GuardedLiteralPrefixModel

namespace ATGPaperIIIGenericScanSource
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModNative ATGPaperIIICNClosedGuard ATGPaperIIIGenericScanGrant
open ATG.GuardedResourcePrograms

theorem exact_literal_grant (m p d : Nat) :
    literalGrant p d (markedCode m) (modCode m)=fixedPrefixGrant p d (markedCode m) (modCode m) := rfl

theorem exact_fixed_grant_implies_H (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d : Nat) (hm : 0<m) (hp : 0<p)
    (G : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p d (markedCode m) (modCode m))) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d) := by
  apply fixed_scan_implies_closedNativeH M HV m p d hm hp
  rw [exact_literal_grant]
  exact G

theorem all_fixed_grants_imply_H (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d : Nat) (hm : 0<m) (hp : 0<p)
    (G : ∀ E C,parseMarked .search E=some C→
      ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p d E C)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d) :=
  exact_fixed_grant_implies_H M HV m p d hm hp (G _ _ (modCode_valid m hm))

end ATGPaperIIIGenericScanSource
#print axioms ATGPaperIIIGenericScanSource.exact_literal_grant
#print axioms ATGPaperIIIGenericScanSource.exact_fixed_grant_implies_H
#print axioms ATGPaperIIIGenericScanSource.all_fixed_grants_imply_H
