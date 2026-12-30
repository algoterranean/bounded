import StandardBridge2430
import PNP.Complexity.ForwardNP.Reduce

/-! The manuscript's ordinary NP=coNP premise in the nondeterministic
class definition is exactly the self-delimiting verifier complement
closure required for A2446, not an additional verifier hypothesis. -/
namespace ATG.C2430
open PNP.Complexity PNP.Problems

def ConventionalNPCoNP : Prop :=
  ∀ L : Language, inNP L → inNP (compl L)

theorem conventional_NPCoNP_iff : ConventionalNPCoNP ↔ ActualNPCoNP := by
  constructor
  · intro h L hL
    exact inNP_iff_inNP_verifier_sd.mp (h L (inNP_iff_inNP_verifier_sd.mpr hL))
  · intro h L hL
    exact inNP_iff_inNP_verifier_sd.mpr (h L (inNP_iff_inNP_verifier_sd.mp hL))

#print axioms conventional_NPCoNP_iff
end ATG.C2430
