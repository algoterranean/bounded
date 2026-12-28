import GeoCutPVModelDigits1103
import GeoCutPVCorr1099

/-! The actual native packed sign-correlation matrix, exact row-major
digits, and the rank-one equations, interpreted in arbitrary models. -/
namespace ATG.GeoCutPVModelCorr1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVCompare ATG.BinaryPVSelect
open ATG.BinaryPVComprehension ATG.GeoCutPVCorr1099 ATG.GeoCutPVIncident1099 ATG.GeoCutPVVerify1099
open ATG.GeoSISPVArithmetic1096
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelRing1102
open ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelPacked1103
open ATG.GeoCutPVModelPackedBit1103 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelCompareLoop1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem divTerm_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M){k:Nat}(a b:Term k)(x:Env M k):
    value M (divT a b) x=divM M (value M a x) (value M b x):=by
  rw [divT_model M h hi,divM_eval M h hi]

theorem modTerm_modelM (M:Structure)(h:AxModel M){k:Nat}(a b:Term k)(x:Env M k):
    value M (modT a b) x=modM M (value M a x) (value M b x):=by
  rw [modT_model,modM_eval M h]

def pairSignM (M:Structure)(k n s:M.Carrier):M.Carrier:=M.func pairSignCode (extend k ![n,s])

theorem pairSign_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(k n s:M.Carrier):
    pairSignM M k n s=if ltM M k (mulM M n n) then xorM M (bitM M s (divM M k n)) (bitM M s (modM M k n)) else zeroM M:=by
  unfold pairSignM pairSignCode pairSignT
  rw [model_compose M h,chooseT_exactM M h hi,leT_correctM M h hi hb,modTerm_modelM M h,value_addM,bitTermM,bitTermM,
      divTerm_modelM M h hi,modTerm_modelM M h,value_twoM,value_zM,value_succM,value_mulM]
  change (if (if M.le (succM M k) (mulM M n n) then oneM M else zeroM M)=zeroM M then zeroM M else
    xorM M (bitM M s (divM M k n)) (bitM M s (modM M k n)))=_
  by_cases hl:ltM M k (mulM M n n)
  · rw [if_pos ((succ_leM M h _ _).mpr hl),if_neg (one_ne_zero M h),if_pos hl]
  · rw [if_neg (fun he=>hl ((succ_leM M h _ _).mp he)),if_pos rfl,if_neg hl]

theorem pairSign_boolM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(k n s:M.Carrier):
    pairSignM M k n s=zeroM M∨pairSignM M k n s=oneM M:=by
  rw [pairSign_modelM M h hi hb];split
  · exact mod_two_booleanM M h hi hb _
  · exact Or.inl rfl

def corrM (M:Structure)(n a s:M.Carrier):M.Carrier:=M.func corrCode ![n,a,s]

theorem corr_modelM (M:Structure)(h:AxModel M)(n a s:M.Carrier):
    corrM M n a s=packM M pairSignCode a ![n,s]:=by
  unfold corrM corrCode packM;rw [model_compose M h]
  change M.func (packedCode pairSignCode) _=M.func (packedCode pairSignCode) _
  congr 1;funext i;fin_cases i <;>rfl

theorem corr_sizeM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n a s:M.Carrier):
    M.le (lenM M (corrM M n a s)) (mulM M n n):=by
  rw [corr_modelM M h]
  apply pack_freeze_lengthM M h hi hb pairSignCode ![n,s] (fun k=>pairSign_boolM M h hi hb _ _ _) (mulM M n n)
  intro j hj
  change pairSignM M j n s=zeroM M
  rw [pairSign_modelM M h hi hb,if_neg (fun he=>lt_not_reverse M h hi hb he hj)]

def cutBitM (M:Structure)(n w i j:M.Carrier):M.Carrier:=bitM M w (addM M (mulM M i n) j)

theorem cutBitT_modelM (M:Structure){k:Nat}(n w i j:Term k)(x:Env M k):
    value M (cutBitT n w i j) x=cutBitM M (value M n x) (value M w x) (value M i x) (value M j x):=by
  unfold cutBitT cutBitM;rw [bitTermM,value_addM,value_mulM]

theorem corr_bitM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n a s i j:M.Carrier)
    (ha:M.le (mulM M n n) (lenM M a))(hi':ltM M i n)(hj:ltM M j n):
    cutBitM M n (corrM M n a s) i j=xorM M (bitM M s i) (bitM M s j):=by
  have hN:n≠zeroM M:=by intro he;rw [he] at hi';exact hi'.2 (le_zero_eq M h hi _ hi'.1)
  have hk:=row_index_ltM M h hi hb n i j hi' hj
  have hkl:=lt_le_transM M h hi hb hk ha
  unfold cutBitM
  rw [corr_modelM M h,pack_bit_ltM M h hi hb pairSignCode ![n,s] (fun k=>pairSign_boolM M h hi hb _ _ _) _ _ hkl]
  change pairSignM M (addM M (mulM M i n) j) n s=_
  rw [pairSign_modelM M h hi hb,if_pos hk]
  obtain ⟨hdiv,hmod⟩:=div_mod_decompM M h hi hb n i j hN hj
  rw [hdiv,hmod]

def RankBitsM (M:Structure)(n w:M.Carrier):Prop:=M.le (lenM M w) (mulM M n n)∧
  ∀ i,ltM M i n→∀ j,ltM M j n→cutBitM M n w i j=xorM M (cutBitM M n w (zeroM M) i) (cutBitM M n w (zeroM M) j)

theorem corr_rankM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n a s:M.Carrier)
    (ha:M.le (mulM M n n) (lenM M a)):RankBitsM M n (corrM M n a s):=by
  refine ⟨corr_sizeM M h hi hb n a s,?_⟩
  intro i hi' j hj
  have hn:ltM M (zeroM M) n:=⟨zero_leM M h _,by intro he;rw [←he] at hi';exact hi'.2 (le_zero_eq M h hi _ hi'.1)⟩
  rw [corr_bitM M h hi hb _ _ _ _ _ ha hi' hj,corr_bitM M h hi hb _ _ _ _ _ ha hn hi',corr_bitM M h hi hb _ _ _ _ _ ha hn hj]
  symm
  exact xor_gaugeM M h hi hb _ _ _ (bit_booleanM M h hi _ _) (bit_booleanM M h hi _ _) (bit_booleanM M h hi _ _)

#print axioms pairSign_modelM
#print axioms corr_sizeM
#print axioms corr_bitM
#print axioms corr_rankM
end
end ATG.GeoCutPVModelCorr1103
