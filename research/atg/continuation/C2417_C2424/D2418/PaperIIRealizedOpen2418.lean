import PaperIIAliasSyntax2418
import PaperIIBinarySourceTerms1071

namespace ATG.PaperII.RealizedOpen2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.PaperII.SourceModel ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinarySourceTerms1071
noncomputable section
abbrev Bits := PaperI.Native.Bits

/-- Every alias language whose symbols have actual code representatives
has *all* its true universal-open formulas satisfied in the actual
source binary quotient, not just the original defining equations.
The full structure has not been enlarged. -/
theorem all_true_alias_open (L : AliasLanguage) (U : Large Bits) (g : Nat → Routine)
    (C : BClosed U g) {n : Nat} (p : AOpen L n)
    (hs : ∀ x : Args n, aliasStandard L x p) :
    ∀ x : Env (model U g C) n, aliasHolds L (model U g C) x p := by
  intro x
  exact (translate_holds_open L _ p x).mp
    (universal_open U g C (translateOpen L p)
      (fun y => (translate_standard_open L p y).mpr (hs y)) x)

#print axioms translate_numerical
#print axioms translate_value
#print axioms translate_standard_open
#print axioms translate_holds_open
#print axioms all_true_alias_open

end
end ATG.PaperII.RealizedOpen2418
