import GeoCutPVModelProgressStep1104

/-! Exact pointwise flip energy balance, using the actual sign bits, actual
rank-one correlation, upper-triangle cost and symmetrical read weight. -/
namespace ATG.GeoCutPVModelEnergyEntry1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelBool1101
open ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelForall1102
open ATG.GeoCutPVModelCorr1103 ATG.GeoCutPVModelRank1103 ATG.GeoCutPVModelEntries1104 ATG.GeoCutPVModelFlip1104
open ATG.GeoCutPVModelProgress1104 ATG.GeoCutPVModelProgressStep1104
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem left_pair_balanceM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v j:M.Carrier)
    (H:LegalCutM M q n a)(hv:ltM M v n)(hj:ltM M j v):
    addM M (costPairM M q n a s j v) (incidentEntryM M q n a (corrM M n a s) v (oneM M) j)=
    addM M (costPairM M q n a (flipM M a v s) j v) (incidentEntryM M q n a (corrM M n a s) v (zeroM M) j):=by
  have hja:ltM M j n:=lt_le_transM M h hi hb hj hv.1
  have ha:=legal_square_clockM M h hi hb _ _ _ H
  have hclock:=legal_clockM M h hi hb _ _ _ H
  have hbj:=lt_le_transM M h hi hb hja hclock
  have hbv:=lt_le_transM M h hi hb hv hclock
  have HJ:bitM M s j=zeroM M∨bitM M s j=oneM M:=bit_booleanM M h hi _ _
  have HV:bitM M s v=zeroM M∨bitM M s v=oneM M:=bit_booleanM M h hi _ _
  unfold costPairM incidentEntryM
  rw [if_neg (Ne.symm hj.2),if_neg (Ne.symm hj.2),
      flip_bitM M h hi hb _ _ _ _ hbj,flip_bitM M h hi hb _ _ _ _ hbv,if_neg hj.2,if_pos rfl,
      corr_bitM M h hi hb _ _ _ _ _ ha hv hja,
      xor_eq_oneM M h hi hb _ _ HV HJ,xor_eq_zeroM M h hi hb _ _ HV HJ,
      weight_symmM M h hi hb q n a v j]
  have hnot:(bitM M s j=notM M (bitM M s v))↔bitM M s v≠bitM M s j:=by
    rw [eq_comm];exact not_eq_bit_iffM M h hi _ _ HV HJ
  rw [hnot]
  by_cases he:bitM M s j=bitM M s v
  · have he':bitM M s v=bitM M s j:=he.symm
    rw [if_pos ⟨hj,he⟩,if_neg (fun hh=>hh he'),if_neg (fun hh=>hh.2 he'),if_pos he',add_zeroM M h,zero_addM M h hi]
  · have he':bitM M s v≠bitM M s j:=Ne.symm he
    rw [if_neg (fun hh=>he hh.2),if_pos he',if_pos ⟨hj,he'⟩,if_neg he',add_zeroM M h,zero_addM M h hi]

theorem right_pair_balanceM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v j:M.Carrier)
    (H:LegalCutM M q n a)(hv:ltM M v n)(hj:ltM M j n)(hvg:M.le v j):
    addM M (costPairM M q n a s v j) (incidentEntryM M q n a (corrM M n a s) v (oneM M) j)=
    addM M (costPairM M q n a (flipM M a v s) v j) (incidentEntryM M q n a (corrM M n a s) v (zeroM M) j):=by
  by_cases he:v=j
  · subst j;unfold costPairM incidentEntryM
    simp [ltM,add_zeroM M h]
  · have hvj:ltM M v j:=⟨hvg,he⟩
    have ha:=legal_square_clockM M h hi hb _ _ _ H
    have hclock:=legal_clockM M h hi hb _ _ _ H
    have hbj:=lt_le_transM M h hi hb hj hclock
    have hbv:=lt_le_transM M h hi hb hv hclock
    have HJ:bitM M s j=zeroM M∨bitM M s j=oneM M:=bit_booleanM M h hi _ _
    have HV:bitM M s v=zeroM M∨bitM M s v=oneM M:=bit_booleanM M h hi _ _
    unfold costPairM incidentEntryM
    rw [if_neg he,if_neg he,
      flip_bitM M h hi hb _ _ _ _ hbv,flip_bitM M h hi hb _ _ _ _ hbj,if_pos rfl,if_neg (Ne.symm he),
      corr_bitM M h hi hb _ _ _ _ _ ha hv hj,
      xor_eq_oneM M h hi hb _ _ HV HJ,xor_eq_zeroM M h hi hb _ _ HV HJ,
      not_eq_bit_iffM M h hi _ _ HV HJ]
    by_cases hs:bitM M s v=bitM M s j <;>simp [hvj,hs,zero_addM M h hi,add_zeroM M h]

theorem pair_awayM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v r c:M.Carrier)
    (H:LegalCutM M q n a)(hr:ltM M r n)(hc:ltM M c n)(hh:¬hitM M v r c):
    costPairM M q n a s r c=costPairM M q n a (flipM M a v s) r c:=by
  unfold costPairM
  by_cases hrc:ltM M r c
  · have hrv:r≠v:=fun he=>hh (Or.inr ⟨he,he ▸ hrc.1⟩)
    have hcv:c≠v:=fun he=>hh (Or.inl ⟨he ▸ hrc,he⟩)
    have hclock:=legal_clockM M h hi hb _ _ _ H
    rw [flip_bitM M h hi hb _ _ _ _ (lt_le_transM M h hi hb hr hclock),flip_bitM M h hi hb _ _ _ _ (lt_le_transM M h hi hb hc hclock),
      if_neg hrv,if_neg hcv]
  · rw [if_neg (fun he=>hrc he.1),if_neg (fun he=>hrc he.1)]

theorem flat_hit_balanceM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v k:M.Carrier)
    (H:LegalCutM M q n a)(hv:ltM M v n)(hh:hitM M v (divM M k n) (modM M k n)):
    addM M (costEntryM M q n a s k) (incidentEntryM M q n a (corrM M n a s) v (oneM M) (progressM M n v k))=
    addM M (costEntryM M q n a (flipM M a v s) k) (incidentEntryM M q n a (corrM M n a s) v (zeroM M) (progressM M n v k)):=by
  unfold costEntryM progressM
  have hc:ltM M (modM M k n) n:=(modM_correct M h hi hb _ _ H.2.1).2
  rcases hh with ⟨hr,he⟩|⟨he,hr⟩
  · rw [he,progress_left_hitM M h hi hb _ _ _ hr]
    exact left_pair_balanceM M h hi hb _ _ _ _ _ _ H hv hr
  · rw [he,progress_row_hitM M h hi _ _ _ hr];exact right_pair_balanceM M h hi hb _ _ _ _ _ _ H hv hc hr

theorem flat_nohitM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v k:M.Carrier)
    (H:LegalCutM M q n a)(hk:ltM M k (mulM M n n))(hh:¬hitM M v (divM M k n) (modM M k n)):
    costEntryM M q n a s k=costEntryM M q n a (flipM M a v s) k:=
  pair_awayM M h hi hb _ _ _ _ _ _ _ H (div_coord_ltM M h hi hb _ _ H.2.1 hk) (modM_correct M h hi hb _ _ H.2.1).2 hh

#print axioms flat_hit_balanceM
#print axioms flat_nohitM
end
end ATG.GeoCutPVModelEnergyEntry1104
