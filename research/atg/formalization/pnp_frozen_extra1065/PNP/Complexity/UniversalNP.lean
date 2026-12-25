import PNP.Complexity.UniversalVerifier
import PNP.Complexity.ForwardNP.Reduce

/-! Actual NTM-based NP membership of the canonical binary language. The
verifier is the fixed raw-input TM, and the self-delimiting verifier-to-NTM
bridge imports only proved machine constructions. The later `UniversalPadding`
module proves the actual padding reduction and NP-completeness endpoint. -/
namespace PNP.Complexity.UniversalBoundedNP

theorem language_inNP : inNP language :=
  inNP_verifier_sd_to_inNP UniversalVerifier.language_inNP_verifier_sd

end PNP.Complexity.UniversalBoundedNP
