import GeoCutPVModelSumBound1103

/-! Actual weight, flat cost and incident summands, interpreted in the
arbitrary model. No external finite-sum or standard integer semantics. -/
namespace ATG.GeoCutPVModelEntries1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVSelect ATG.BinaryPVCompare
open ATG.GeoCutPVCost1099 ATG.GeoCutPVIncident1099 ATG.GeoCutPVSum1099 ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVSums1097
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelClockMul1102 ATG.GeoCutPVModelRing1102
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelDigits1103
open ATG.GeoCutPVModelPowerShift1102 ATG.GeoCutPVModelCorr1103 ATG.GeoCutPVModelRank1103
open ATG.GeoCutPVModelSum1103 ATG.GeoCutPVModelSumBound1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem half_leM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):M.le (mspM M a (oneM M)) a:=by
  rcases binary_cases M h a with he|ho
  · change a=doubleM M (mspM M a (oneM M)) at he
    have hg:=add_ge_left M h hi (mspM M a (oneM M)) (mspM M a (oneM M))
    rw [←double_addM M h hi,←he] at hg;exact hg
  · change a=succM M (doubleM M (mspM M a (oneM M))) at ho
    have hg:=add_ge_left M h hi (mspM M a (oneM M)) (mspM M a (oneM M))
    rw [←double_addM M h hi] at hg
    have hp:=right_mono M h hi _ _ hg;rw [←ho] at hp;exact hp

theorem shift_leM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):∀ j,M.le (mspM M a j) a:=by
  let F:OpenFormula 2:=.le (ms (.var 1) (.var 0)) (.var 1)
  apply open_induction M hi F ![a] (fun j=>M.le (mspM M a j) a)
  · intro j;change M.le (value M (ms (.var 1) (.var 0)) (extend j ![a])) a↔_
    rw [value_mspM];rfl
  · rw [msp_zeroM M h];exact le_reflM M h hi _
  · intro j ih;rw [msp_nextM M h hi hb];exact le_transM M h hi hb _ _ ih _ (half_leM M h hi hb _)

def readM (M:Structure)(q n a i j:M.Carrier):M.Carrier:=
  modM M (mspM M a (mulM M (lenM M q) (addM M (mulM M i n) j))) (powM M q)

theorem readT_modelM (M:Structure)(h:AxModel M){k:Nat}(q n a i j:Term k)(x:Env M k):
    value M (readT q n a i j) x=readM M (value M q x) (value M n x) (value M a x) (value M i x) (value M j x):=by
  unfold readT readM
  have he:value M (.app cellCode ![q,n,a,i,j]) x=M.func cellCode ![value M q x,value M n x,value M a x,value M i x,value M j x]:=by
    change M.func cellCode _=_;congr 1;funext j;fin_cases j <;>rfl
  rw [he];unfold cellCode;rw [model_compose M h,cellTerm_model,modM_eval M h];rfl

theorem read_leM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a i j:M.Carrier):
    M.le (readM M q n a i j) a:=by
  unfold readM
  exact le_transM M h hi hb _ _ (shift_leM M h hi hb a _) _ (mod_leM M h hi hb _ _ (sh_one_nonzeroM M h hi hb q))

def weightM (M:Structure)(q n a i j:M.Carrier):M.Carrier:=
  if M.le i j then readM M q n a i j else readM M q n a j i

theorem weightT_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){k:Nat}(q n a i j:Term k)(x:Env M k):
    value M (weightT q n a i j) x=weightM M (value M q x) (value M n x) (value M a x) (value M i x) (value M j x):=by
  unfold weightT weightM;rw [chooseT_exactM M h hi,leT_correctM M h hi hb,readT_modelM M h,readT_modelM M h]
  by_cases he:M.le (value M i x) (value M j x) <;>simp [he,one_ne_zero M h]

theorem weight_leM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a i j:M.Carrier):M.le (weightM M q n a i j) a:=by
  unfold weightM;split <;> exact read_leM M h hi hb _ _ _ _ _

theorem weight_symmM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a i j:M.Carrier):
    weightM M q n a i j=weightM M q n a j i:=by
  unfold weightM
  by_cases he:i=j
  · subst j;rfl
  · rcases le_totalM M h hi j i with hij|hji
    · have hnot:¬M.le j i:=fun hh=>he (le_antisymmM M h hi hb _ _ hij hh)
      rw [if_pos hij,if_neg hnot]
    · have hnot:¬M.le i j:=fun hh=>he (le_antisymmM M h hi hb _ _ hh hji)
      rw [if_neg hnot,if_pos hji]

def costPairM (M:Structure)(q n a s i j:M.Carrier):M.Carrier:=
  if ltM M i j ∧ bitM M s i=bitM M s j then weightM M q n a i j else zeroM M

def costEntryM (M:Structure)(q n a s k:M.Carrier):M.Carrier:=costPairM M q n a s (divM M k n) (modM M k n)

theorem costEntry_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s k:M.Carrier):
    value M costEntryT (extend k ![q,n,a,s])=costEntryM M q n a s k:=by
  unfold costEntryT costEntryM costPairM
  rw [chooseT_exactM M h hi,weightT_modelM M h hi hb,value_zM,value_mulM,leT_correctM M h hi hb,eqT_correctM M h hi hb,
    value_succM,divTerm_modelM M h hi,modTerm_modelM M h,bitTermM,bitTermM,divTerm_modelM M h hi,modTerm_modelM M h]
  change (if mulM M (if M.le (succM M (divM M k n)) (modM M k n) then oneM M else zeroM M)
    (if bitM M s (divM M k n)=bitM M s (modM M k n) then oneM M else zeroM M)=zeroM M then zeroM M else
      weightM M q n a (divM M k n) (modM M k n))=_
  by_cases hl:ltM M (divM M k n) (modM M k n) <;> by_cases he:bitM M s (divM M k n)=bitM M s (modM M k n)
  · rw [if_pos ((succ_leM M h _ _).mpr hl),if_pos he,mul_oneM M h hi,if_neg (one_ne_zero M h),if_pos ⟨hl,he⟩]
  · rw [if_pos ((succ_leM M h _ _).mpr hl),if_neg he,mul_zeroM M h,if_pos rfl,if_neg (fun hh=>he hh.2)]
  · rw [if_neg (fun hh=>hl ((succ_leM M h _ _).mp hh)),if_pos he,zero_mulM M h hi,if_pos rfl,if_neg (fun hh=>hl hh.1)]
  · rw [if_neg (fun hh=>hl ((succ_leM M h _ _).mp hh)),if_neg he,mul_zeroM M h,if_pos rfl,if_neg (fun hh=>hl hh.1)]

theorem costEntry_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s k:M.Carrier):
    M.le (value M costEntryT (extend k ![q,n,a,s])) a:=by
  rw [costEntry_modelM M h hi hb];unfold costEntryM costPairM
  split
  · exact weight_leM M h hi hb _ _ _ _ _
  · exact zero_leM M h _

def incidentEntryM (M:Structure)(q n a w i v j:M.Carrier):M.Carrier:=
  if i=j then zeroM M else if cutBitM M n w i j=v then weightM M q n a i j else zeroM M

theorem entryT_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i v j:M.Carrier):
    value M entryT (extend j ![q,n,a,w,i,v])=incidentEntryM M q n a w i v j:=by
  unfold entryT incidentEntryM
  rw [chooseT_exactM M h hi,chooseT_exactM M h hi,eqT_correctM M h hi hb,eqT_correctM M h hi hb,cutBitT_modelM,
    weightT_modelM M h hi hb,value_zM]
  change (if (if i=j then oneM M else zeroM M)=zeroM M then
    (if (if cutBitM M n w i j=v then oneM M else zeroM M)=zeroM M then zeroM M else weightM M q n a i j) else zeroM M)=_
  by_cases he:i=j <;>by_cases hv:cutBitM M n w i j=v <;>simp [he,hv,one_ne_zero M h]

theorem incidentEntry_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i v j:M.Carrier):
    M.le (value M entryT (extend j ![q,n,a,w,i,v])) a:=by
  rw [entryT_modelM M h hi hb];unfold incidentEntryM;split
  · exact zero_leM M h _
  · split
    · exact weight_leM M h hi hb _ _ _ _ _
    · exact zero_leM M h _

theorem product_guardM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(b a:M.Carrier):
    ltM M (mulM M b a) (mulM M (succM M b) (succM M a)):=by
  rw [mul_succM M h,mul_succ_leftM M h hi]
  exact le_lt_transM M h hi hb (add_ge_left M h hi _ _) (add_pos_right M h hi hb _ _ (succ_ne_zero M h _))

#print axioms costEntry_modelM
#print axioms entryT_modelM
#print axioms product_guardM
end
end ATG.GeoCutPVModelEntries1104
