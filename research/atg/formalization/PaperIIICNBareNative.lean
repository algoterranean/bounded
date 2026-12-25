import PaperIIICNBarePadding
import PaperIIINativeOnly

namespace ATGPaperIIICNBareNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIBitGuard ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength
open ATGPaperIIICNExponent ATGPaperIIICNBareLaws
open ATGPaperIIINativeOnly ATGPaperIIIModEntail ATGPaperIIIV0Arith

/-- One physical native witness, with only the original pure-number CN guard
    in the antecedent. No doubling-table or auxiliary residue existential. -/
def pureNativeH (m p d : Nat) : FullFormula :=
  .implies (.bounded (pureGuard cnExp p d)) (nativeOnly m)

theorem pureNative_iff_certificate_prefix (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d : Nat) (hm : 0<m) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH m p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m p d)) := by
  rw [← cnPureH_iff_certificateH_bare M HV m p d]
  constructor
  · intro h n s hg
    exact (nativeOnly_iff M HV m hm n s).mp (h n s hg)
  · intro h n s hg
    exact (nativeOnly_iff M HV m hm n s).mpr (h n s hg)

theorem pureNative_order (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d q e : Nat) (hm : 0<m) (hd : 0<d) (hcross : p*e≤q*d) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH m q e)) →
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH m p d)) := by
  intro h
  apply (pureNative_iff_certificate_prefix M HV m p d hm).mpr
  exact H_order M HV m p d q e hd hcross
    ((pureNative_iff_certificate_prefix M HV m q e hm).mp h)

theorem pureNative_product (M : Model) (HV : Satisfies M V0.Axiom)
    (m k p d : Nat) (hm : 0<m) (hk : 0<k) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH (m*k) p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH m p d)) ∧
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH k p d)) := by
  rw [pureNative_iff_certificate_prefix M HV _ p d (Nat.mul_pos hm hk),
    pureNative_iff_certificate_prefix M HV m p d hm,pureNative_iff_certificate_prefix M HV k p d hk]
  exact H_product_V0 M m k p d hm hk HV

theorem pureNative_power (M : Model) (HV : Satisfies M V0.Axiom)
    (m e p d : Nat) (hm : 0<m) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH (m^(e+1)) p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH m p d)) := by
  rw [pureNative_iff_certificate_prefix M HV _ p d (Nat.pow_pos hm),
      pureNative_iff_certificate_prefix M HV m p d hm]
  exact H_power_V0 M m e p d hm HV

end ATGPaperIIICNBareNative
#print axioms ATGPaperIIICNBareNative.pureNative_iff_certificate_prefix
#print axioms ATGPaperIIICNBareNative.pureNative_order
#print axioms ATGPaperIIICNBareNative.pureNative_product
#print axioms ATGPaperIIICNBareNative.pureNative_power
