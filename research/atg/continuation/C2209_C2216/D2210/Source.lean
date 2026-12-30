import Z2163base
namespace D2210Source
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146
noncomputable section

-- Both properties of the same actual formed paid notation scanner:
-- it stores only one Boolean aggregate and nevertheless computes the
-- entire explicit packed CNF satisfaction relation. Literal historic
-- arbitrary base fields and assignment parameters retained at each step.
def scannerInterface : Form 4 :=
  .and (boolForm (appY (flagScan baseSatFlag) (.var 0)))
    (.and
      (.imp (numericBaseAll (.var 0) (.var 1) (.var 2) (.var 3))
        (.eq (flagScanAt baseSatFlag (.var 0) (.var 1) (.var 2) (.var 3)) C1))
      (.imp (.eq (flagScanAt baseSatFlag (.var 0) (.var 1) (.var 2) (.var 3)) C1)
        (numericBaseAll (.var 0) (.var 1) (.var 2) (.var 3))))

theorem scannerInterface_source : Derives [] scannerInterface :=
  Derives.andI (flag_scan_bool baseSatFlag baseSatFlag_bool)
    (baseEquivalent_source (.var 0) (.var 1) (.var 2) (.var 3))

theorem archivedScannerInterface :
    Archived.PrintedProvable (Archived.closeAll scannerInterface) :=
  exact_archived_transfer _ scannerInterface_source

#print axioms scannerInterface_source
#print axioms archivedScannerInterface
end
end D2210Source
