import PaperIIExactSourceTransfer2434
import PaperIIConventionalNative1068
import BinaryPVConcreteBridge

/-! Exact conventional P≠NP implication needed for I2's negative model.
The standard false direction only needs the already checked native
decider→ordinary SAT simulation / NP-completeness direction; the
reverse conventional-to-native compiler is not needed. -/
namespace ATG.PaperII.ExactNegative2442
open ATG.BinaryPVFOL ATG.BinaryPVConcreteBridge ATG.BinaryPVLiteralGrammar
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.ConventionalNative1068
open ATG.StandardV0
open PaperI.OrdinaryVerifier PaperI.StandardClocked PaperI.HardNative PaperI.RawSearchDecisionCompiler PNP.Complexity
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section

theorem standard_Dbin_false (hne : PneqNP) :
    ¬Holds standardStructure Fin.elim0 BinaryTDec := by
  intro h
  unfold BinaryTDec closed at h
  have hOld := (compile_exact standardBridge _ _ _ _).mp h
  have hClock := (standard_ordinary_TDec_native _ _).mp hOld
  exact conventional_PneqNP_implies_no_native_clocked hne
    (native_clocked_equiv_poly.mpr (native_polySAT_equiv_clockSAT.mpr hClock))

/-- I2's ordinary P≠NP negative half, with all true universal-open
axioms and every inherited sharp induction instance present. -/
theorem standard_Dbin_nonproof (hne : PneqNP) :
    ¬TrueSharpProvable BinaryTDec :=
  exact_standard_nonproof (standard_Dbin_false hne)

#print axioms standard_Dbin_false
#print axioms standard_Dbin_nonproof
end
end ATG.PaperII.ExactNegative2442
