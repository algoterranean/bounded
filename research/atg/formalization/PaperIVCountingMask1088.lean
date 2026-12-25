import PaperIVCountingSource1088
import PaperIVCoordinateField1087
namespace ATG.PaperIVCounting1088
open ATG.PaperIVCoordinate1077 ATG.PaperIVCoordinate1087 ATG.PaperIVBalanced1079
open ATG.PaperIVFieldCoordinate1080 ATG.PaperIVCharTwoField1081
open Polynomial

abbrev ActualMasks (d : Nat) (xs : List Bool) :=
  {bs : List Bool // verify d xs bs=true}

theorem circuitQuery_decode {n k : Nat} (G : Program n k) (out : Wire n k) :
    decode (circuitQueryBits G out)=some (cnfQuery (circuitCNF G out)) := by
  rw [circuitQueryBits,circuitSourceBits,reduction_roundtrip]
  exact cnfBits_decode _

theorem circuitMask_iff {n k : Nat} (G : Program n k) (out : Wire n k)
    (d : Nat) (hd : 2≤d) (mask : List Bool) :
    verify d (circuitQueryBits G out) mask=true ↔
      mask∈masks (literalWeights (circuitCNF G out)).length ∧
      weightedSum (literalWeights (circuitCNF G out)) mask=
        digitCode (targetDigits (n+k+1) (2+(n+k)*8)) := by
  exact verifier_exact d _ _ (circuitQuery_decode G out)
    (cnfQuery_valid (circuitCNF G out) d hd) mask

def maskVerifierEquiv {n k : Nat} (G : Program n k) (out : Wire n k)
    (d : Nat) (hd : 2≤d) :
    MaskLists (circuitCNF G out) ≃ ActualMasks d (circuitQueryBits G out) where
  toFun a := ⟨a.val,(circuitMask_iff G out d hd a.val).mpr a.property⟩
  invFun a := ⟨a.val,(circuitMask_iff G out d hd a.val).mp a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Direct bijection from the actual accepting inputs of the typed circuit
to actual accepted bitstrings of the binary query verifier. In particular
not just equality of unrepresented integer counts. -/
def circuitActualMaskEquiv {n k : Nat} (G : Program n k) (out : Wire n k)
    (d : Nat) (hd : 2≤d) :
    AcceptingInputs G out ≃ ActualMasks d (circuitQueryBits G out) :=
  ((circuitSatEquiv G out).trans ((cnfMaskEquiv (circuitCNF G out)).trans
    (maskListEquiv (circuitCNF G out)))).trans (maskVerifierEquiv G out d hd)

theorem actualMask_length {n k : Nat} (G : Program n k) (out : Wire n k)
    (d : Nat) (hd : 2≤d) (mask : ActualMasks d (circuitQueryBits G out)) :
    mask.val.length=18*(n+k)+6 := by
  have h := (circuitMask_iff G out d hd mask.val).mp mask.property
  have hl := (mem_masks_iff _ _).mp h.1
  rw [hl]
  simp [literalWeights]
  ring

theorem circuitActualMask_count {n k : Nat} (G : Program n k) (out : Wire n k)
    (d : Nat) (hd : 2≤d) :
    Nat.card (ActualMasks d (circuitQueryBits G out))=Nat.card (AcceptingInputs G out) :=
  Nat.card_congr (circuitActualMaskEquiv G out d hd).symm

open ATG.PaperIVPrimeConstruct1081
/-- Actual finite irreducible field query for a compiled typed circuit,
with residue exactly its accepting-input count, for each odd prime. -/
theorem circuitOddField {n k : Nat} (G : Program n k) (out : Wire n k)
    (p : Nat) (hp : p.Prime) (hp2 : p≠2) :
    ∃ b : ZMod p, ∃ x : Pair p, ∃ hb : Irreducible (X^2-C b : (ZMod p)[X]),
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
      chooseParams p=some (b,x) ∧
      Irreducible (powerBinomial (pairEval b x) (cnfQuery (circuitCNF G out)).depth) ∧
      (baseCoordinate b (actualFieldCoordinate 2 (cnfQuery (circuitCNF G out))
        (pairEval b x) (by decide))).val=Nat.card (AcceptingInputs G out)%p := by
  have h := odd_actual_query p hp hp2 (circuitQueryBits G out) _
    (circuitQuery_decode G out) (cnfQuery_valid (circuitCNF G out) _ (by decide))
  rw [circuitQueryBits_count G out 2 (by decide)] at h
  exact h

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Irreducible quad) := ⟨quad_irreducible⟩

theorem circuitParityField {n k : Nat} (G : Program n k) (out : Wire n k) :
    Irreducible (X^(3^(cnfQuery (circuitCNF G out)).depth)-C a4) ∧
    (parityBase (actualFieldCoordinate 3 (cnfQuery (circuitCNF G out)) a4 (by decide))).val=
      Nat.card (AcceptingInputs G out)%2 := by
  have h := parity_actual_query (circuitQueryBits G out) _
    (circuitQuery_decode G out) (cnfQuery_valid (circuitCNF G out) _ (by decide))
  rw [circuitQueryBits_count G out 3 (by decide)] at h
  exact h

#print axioms circuitQuery_decode
#print axioms circuitMask_iff
#print axioms maskVerifierEquiv
#print axioms circuitActualMaskEquiv
#print axioms actualMask_length
#print axioms circuitActualMask_count
#print axioms circuitOddField
#print axioms circuitParityField
end ATG.PaperIVCounting1088
