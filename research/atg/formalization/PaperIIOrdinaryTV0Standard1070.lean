import PaperIIConventionalFullEquivalence1069
import MonotoneTV0
/-! Standard truth correspondence of the actual old-language ordinary
TDec sentence, not the expanded checker-name sentence. Both already
checked actual native formulations agree with conventional PeqNP.
The literal old TV0 theory has the actual standard model. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.OrdinaryTV0Standard1070
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.MonotoneTV0
open PNP.Complexity
open PaperI.StandardClocked PaperI.OrdinaryVerifier PaperI.HardNative
open ConventionalNative1068 ConventionalFullEquivalence1069
noncomputable section

theorem standard_old_ordinary_iff (n:NEnv stdCanonical)(s:SEnv stdCanonical):
    Holds stdCanonical n s OrdinaryTDecFormula↔PeqNP:=
  (standard_ordinary_TDec_native n s).trans
    (native_polySAT_equiv_clockSAT.symm.trans
      (native_clocked_equiv_poly.symm.trans conventional_PeqNP_iff_native.symm))

theorem standard_old_ordinary_false (hne:PneqNP)(n:NEnv stdCanonical)(s:SEnv stdCanonical):
    ¬Holds stdCanonical n s OrdinaryTDecFormula :=
  fun h=>hne ((standard_old_ordinary_iff n s).mp h)

theorem old_tv0_nonproof_if_conventional_PneqNP (hne:PneqNP):
    ¬Provable TV0Axiom OrdinaryTDecFormula:=by
  let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
  let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  exact countermodel_nonproof stdCanonical std_satisfies_TV0 n s (standard_old_ordinary_false hne n s)

#print axioms standard_old_ordinary_iff
#print axioms standard_old_ordinary_false
#print axioms old_tv0_nonproof_if_conventional_PneqNP
end
end ATG.PaperII.OrdinaryTV0Standard1070
