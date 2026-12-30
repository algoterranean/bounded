import GeoCutPVModelEntries1104

/-! The literal flip compiler and its bits in arbitrary models. -/
namespace ATG.GeoCutPVModelFlip1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVSelect ATG.BinaryPVCompare
open ATG.GeoCutPVCost1099 ATG.GeoCutPVIncident1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelPowerShift1102 ATG.GeoCutPVModelPackShift1103
open ATG.GeoCutPVModelPacked1103 ATG.GeoCutPVModelPackedBit1103 ATG.GeoCutPVModelDigits1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def flipBitM (M:Structure)(j i s:M.Carrier):M.Carrier:=M.func flipBitCode (extend j ![i,s])

theorem flipBit_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(j i s:M.Carrier):
    flipBitM M j i s=if j=i then notM M (bitM M s j) else bitM M s j:=by
  unfold flipBitM flipBitCode flipBitT
  rw [model_compose M h,chooseT_exactM M h hi,eqT_correctM M h hi hb,notTerm_model,bitTermM]
  change (if (if j=i then oneM M else zeroM M)=zeroM M then bitM M s j else notM M (bitM M s j))=_
  by_cases he:j=i <;>simp [he,one_ne_zero M h]

theorem flipBit_boolM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(j i s:M.Carrier):
    flipBitM M j i s=zeroM M∨flipBitM M j i s=oneM M:=by
  rw [flipBit_modelM M h hi hb];split
  · rw [not_exactM M h hi];split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact bit_booleanM M h hi _ _

def flipM (M:Structure)(a i s:M.Carrier):M.Carrier:=M.func flipCode (extend a ![i,s])

theorem flipM_pack (M:Structure)(a i s:M.Carrier):flipM M a i s=packM M flipBitCode a ![i,s]:=rfl

theorem flip_lengthM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a i s:M.Carrier):
    M.le (lenM M (flipM M a i s)) (lenM M a):=
  pack_lengthM M h hi hb flipBitCode ![i,s] (fun j=>flipBit_boolM M h hi hb j i s) a

theorem flip_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a i s:M.Carrier):
    M.le (flipM M a i s) (powM M a):=
  (shift_end_lt_powM M h hi hb _ _ (pack_clearM M h hi hb flipBitCode ![i,s] (fun j=>flipBit_boolM M h hi hb j i s) a)).1

theorem flip_bitM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a i s j:M.Carrier)
    (hj:ltM M j (lenM M a)):
    bitM M (flipM M a i s) j=if j=i then notM M (bitM M s j) else bitM M s j:=by
  rw [flipM_pack,pack_bit_ltM M h hi hb flipBitCode ![i,s] (fun j=>flipBit_boolM M h hi hb j i s) _ _ hj]
  exact flipBit_modelM M h hi hb j i s

theorem not_eq_bit_iffM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier)
    (ha:a=zeroM M∨a=oneM M)(hb:b=zeroM M∨b=oneM M):notM M a=b↔a≠b:=by
  rcases ha with rfl|rfl <;>rcases hb with rfl|rfl <;>
    rw [not_exactM M h hi] <;>simp [one_ne_zero M h,Ne.symm (one_ne_zero M h)]

theorem xor_eq_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier)
    (ha:a=zeroM M∨a=oneM M)(hc:b=zeroM M∨b=oneM M):xorM M a b=zeroM M↔a=b:=by
  rcases ha with rfl|rfl <;>rcases hc with rfl|rfl <;>
    simp [xor_zero_leftM M h hi hb (Or.inl rfl),xor_zero_leftM M h hi hb (Or.inr rfl),xor_commM M h hi (oneM M) (zeroM M),xor_one_oneM M h hi hb,one_ne_zero M h,Ne.symm (one_ne_zero M h)]

theorem xor_eq_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier)
    (ha:a=zeroM M∨a=oneM M)(hc:b=zeroM M∨b=oneM M):xorM M a b=oneM M↔a≠b:=by
  rcases ha with rfl|rfl <;>rcases hc with rfl|rfl <;>
    simp [xor_zero_leftM M h hi hb (Or.inl rfl),xor_zero_leftM M h hi hb (Or.inr rfl),xor_commM M h hi (oneM M) (zeroM M),xor_one_oneM M h hi hb,one_ne_zero M h,Ne.symm (one_ne_zero M h)]

#print axioms flip_bitM
#print axioms flip_boundM
#print axioms xor_eq_oneM
end
end ATG.GeoCutPVModelFlip1104
