import GateObject
import D2146inc
namespace Z2147
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138
noncomputable section
set_option maxHeartbeats 5000000

theorem numericBase_exact {n:Nat} (bc w base B:Term n) :
  Z2147.numericBaseAll bc w base B = D2146.numericBaseAll bc w base B := rfl

def coverageExists {n:Nat} (bc w base oldW oldPack iw info A:Term n) : Form n :=
  .some (.all (indexedCoverageBody (weaken bc) (weaken w) (weaken base)
      (weaken oldW) (weaken oldPack) (weaken iw) (weaken info) (weaken A) (.var 0)))

theorem verified_receipt_refutes_extension {n:Nat} (p gc c w base bc rows cap gs oldW oldPack iw info A : Term n) :
    Derives [] (.imp (D2146.receiptHead p gc c w base bc rows cap gs)
      (.not (coverageExists bc w base oldW oldPack iw info A))) := by
  apply Derives.impI; apply Derives.notI
  let H:=D2146.receiptHead p gc c w base bc rows cap gs
  let E:=coverageExists bc w base oldW oldPack iw info A
  let Γ:List (Form n):=[E,H]
  have hx:Derives Γ E:=Derives.hyp (by simp [Γ])
  apply Derives.exE hx
  let B:Form (n+1):=.all (indexedCoverageBody (weaken bc) (weaken w) (weaken base)
      (weaken oldW) (weaken oldPack) (weaken iw) (weaken info) (weaken A) (.var 0))
  let Δ:List (Form (n+1)):=B::Γ.map up
  have hb:Derives Δ B:=Derives.hyp (by simp [Δ])
  have hh:Derives Δ (up H):=Derives.hyp (by simp [Δ,Γ])
  unfold H at hh
  rw [D2146.receiptHead_up] at hh
  have hs:=Derives.impE (weak0 (indexed_coverage_source (weaken bc) (weaken w) (weaken base)
      (weaken oldW) (weaken oldPack) (weaken iw) (weaken info) (weaken A) (.var 0))) hb
  have hr:=Derives.impE (weak0 (D2146.receiptRefutes_source (weaken p) (weaken gc) (weaken c) (weaken w)
      (weaken base) (weaken bc) (weaken rows) (weaken cap) (weaken gs) (.var 0))) hh
  exact Derives.notE hr hs

theorem archived_verified_receipt_refutes_extension
    (p gc c w base bc rows cap gs oldW oldPack iw info A : Term 14) :
    Archived.PrintedProvable (Archived.closeAll (.imp (D2146.receiptHead p gc c w base bc rows cap gs)
      (.not (coverageExists bc w base oldW oldPack iw info A)))) :=
  exact_archived_transfer _ (verified_receipt_refutes_extension p gc c w base bc rows cap gs oldW oldPack iw info A)

#print axioms numericBase_exact
#print axioms verified_receipt_refutes_extension
#print axioms archived_verified_receipt_refutes_extension
end
end Z2147
