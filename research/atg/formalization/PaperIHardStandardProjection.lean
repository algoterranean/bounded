import PaperIHardStandardMatrix

namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.VirtualWordSyntax ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem standard_projection_specs (q b T : Nat) (E Z f w o : Bits)
    (hout:∀ i<o.length,Z.getD (finalOutBit q b f.length T i) false=o.getD i false) :
    let ν:=lowerNums listModel q b f.length T o.length w.length
    let s:=lowerPhysical listModel E Z (pairEncode f w)
    projectionSpec listModel ν s 2 (mark f) ∧ projectionSpec listModel ν s 3 (mark o) ∧
      projectionSpec listModel ν s 5 (mark w) := by
  dsimp only
  refine ⟨⟨by simp [projectionLen,evalTerm,lowerNums,listModel,mark],?_⟩,
    ⟨by simp [projectionLen,evalTerm,lowerNums,listModel,mark],?_⟩,
    ⟨by simp [projectionLen,evalTerm,lowerNums,listModel,mark],?_⟩⟩
  · intro i
    change Nat at i
    change (mark f).getD i false=true↔i=f.length∨((i≤f.length∧i≠f.length)∧(pairEncode f w).getD (f.length+1+i) false=true)
    rw [marked_bit_view]
    by_cases hi:i<f.length
    · rw [pair_first_data f w i hi]
      simp [Nat.lt_iff_le_and_ne]
    · have hnot:¬(i≤f.length∧i≠f.length) := by omega
      simp [hi,hnot]
  · intro i
    change Nat at i
    have haddr:evalTerm listModel (push i (lowerNums listModel q b f.length T o.length w.length))
        (lowerPhysical listModel E Z (pairEncode f w)) (projectionAddress 3 1 (.var 0))=
          finalOutBit q b f.length T i := by
      simp [projectionAddress,dynOutBit,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,
        dynQ,dynB,dynN,dynT,dynK,free,add,mul,numeral,succ,one,zero,evalTerm,listModel,push,lowerNums,
        eval_natTerm_expanded,finalOutBit,rowBaseN,outBase,cellBase,headBase,headWidth,cellWidth,tapes,outWidth,
        stateWidth,inWidth]
      ring
    rw [haddr]
    change (mark o).getD i false=true↔i=o.length∨((i≤o.length∧i≠o.length)∧Z.getD (finalOutBit q b f.length T i) false=true)
    rw [marked_bit_view]
    by_cases hi:i<o.length
    · rw [hout i hi]
      simp [Nat.lt_iff_le_and_ne]
    · have hnot:¬(i≤o.length∧i≠o.length) := by omega
      simp [hi,hnot]
  · intro i
    change Nat at i
    change (mark w).getD i false=true↔i=w.length∨((i≤w.length∧i≠w.length)∧(pairEncode f w).getD (f.length+1+f.length+i) false=true)
    rw [marked_bit_view]
    by_cases hi:i<w.length
    · rw [pair_second_data f w i hi]
      simp [Nat.lt_iff_le_and_ne]
    · have hnot:¬(i≤w.length∧i≠w.length) := by omega
      simp [hi,hnot]

theorem standard_virtual_matrix (p : Formula) (hp:noStringEquality p) (q b T : Nat) (E Z f w o : Bits)
    (hout:∀ i<o.length,Z.getD (finalOutBit q b f.length T i) false=o.getD i false)
    (hm:Eval listModel (lowerNums listModel q b f.length T o.length w.length)
      (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w)) p) :
    Eval listModel (lowerNums listModel q b f.length T o.length w.length)
      (lowerPhysical listModel E Z (pairEncode f w)) (virtFormula lowerView 0 p) := by
  obtain ⟨hf,ho,ha⟩:=standard_projection_specs q b T E Z f w o hout
  exact (lowerVirtual_eval listModel p hp _ E Z (pairEncode f w) (mark f) (mark o) (mark w) hf ho ha).mpr hm

#print axioms standard_projection_specs
#print axioms standard_virtual_matrix
end
end PaperI.HardNative
