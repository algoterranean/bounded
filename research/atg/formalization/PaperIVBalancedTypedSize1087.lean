import PaperIVBalancedTypedUnique1087

namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1085

/-- Exact polynomial upper bound on the actual raw source table words
and their canonical trimmed representation. This counts both
independent descriptors and both selected-output maps. -/
def sourceBits (n k l w:Nat) :=
    3*sourceM n k*(sourceR n k+1)+sourceM n k+
    3*sourceM n l*(sourceR n l+1)+sourceM n l+
    (n+1)*(sourceR n k+1)+w*(sourceR n l+1)

def storedSourceBits {n k l w:Nat} (L:LOC n k l w) :=
  (sourceDescriptor L.N 0).val.length+(sourceDescriptor L.N 1).val.length+
  (sourceDescriptor L.N 2).val.length+(sourceDescriptor L.N 3).val.length+
  (sourceDescriptor L.C 0).val.length+(sourceDescriptor L.C 1).val.length+
  (sourceDescriptor L.C 2).val.length+(sourceDescriptor L.C 3).val.length+
  (nextSelector L).val.length+(costSelector L).val.length

theorem typed_source_size {n k l w:Nat} (L:LOC n k l w) :
    storedSourceBits L≤sourceBits n k l w := by
  have hN0:=source_descriptor_operand_size L.N 0 (by decide)
  have hN1:=source_descriptor_operand_size L.N 1 (by decide)
  have hN2:=source_descriptor_operand_size L.N 2 (by decide)
  have hN3:=source_descriptor_tag_size L.N
  have hC0:=source_descriptor_operand_size L.C 0 (by decide)
  have hC1:=source_descriptor_operand_size L.C 1 (by decide)
  have hC2:=source_descriptor_operand_size L.C 2 (by decide)
  have hC3:=source_descriptor_tag_size L.C
  have hN:=next_selector_size L
  have hC:=cost_selector_size L
  unfold storedSourceBits sourceBits
  rw [Nat.mul_assoc 3 (sourceM n k),Nat.mul_assoc 3 (sourceM n l)]
  omega

theorem typed_rank_witness_size (n k l w rp D:Nat) (O W:stdCanonical.Str)
    (hD:D+1=typedDim n k l w rp)
    (h:Eval stdCanonical (numEnv D (typedRows n k l w rp)) (strEnv O W) sparseRankSpec) :
    Nat.le W.val.length (Nat.succ (Nat.mul (typedDim n k l w rp) (typedDim n k l w rp))) := by
  have hl:=((matrixLayout_semantics _ _ _).mp h.2.2.1).1
  change W.val.length≤(D+1)*(D+1)+1 at hl
  rwa [hD] at hl

end ATG.PaperIVBalanced1087
