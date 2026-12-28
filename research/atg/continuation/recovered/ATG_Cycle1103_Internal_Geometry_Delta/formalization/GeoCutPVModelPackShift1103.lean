import GeoCutPVModelForall1102

/-! Actual power insertion and shift laws for the packed-code compiler.
All formulas used for induction are literal open formulas. -/
namespace ATG.GeoCutPVModelPackShift1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVGrammarBits
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelClockMul1102 ATG.GeoCutPVModelPowerShift1102
noncomputable section
set_option maxHeartbeats 4000000

theorem shift_lt_implies_ltM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):∀ j,
    ltM M (mspM M a j) (mspM M b j)→ltM M a b:=by
  let f:OpenFormula 3:=.imp (.and (.le (ms (.var 1) (.var 0)) (ms (.var 2) (.var 0)))
      (.not (.eq (ms (.var 1) (.var 0)) (ms (.var 2) (.var 0)))))
    (.and (.le (.var 1) (.var 2)) (.not (.eq (.var 1) (.var 2))))
  apply open_induction M hi f ![a,b] (fun j=>ltM M (mspM M a j) (mspM M b j)→ltM M a b)
  · intro j;change ((M.le (value M (ms (.var 1) (.var 0)) (extend j ![a,b])) (value M (ms (.var 2) (.var 0)) (extend j ![a,b]))∧
      value M (ms (.var 1) (.var 0)) (extend j ![a,b])≠value M (ms (.var 2) (.var 0)) (extend j ![a,b]))→(M.le a b∧a≠b))↔_
    simp only [value_mspM];rfl
  · rw [msp_zeroM M h,msp_zeroM M h];exact id
  · intro j ih hj
    exact ih (double_lt_children M h hi hb hj (msp_parityM M h a j) (msp_parityM M h b j))

theorem half_add_evenM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    mspM M (addM M a (doubleM M b)) (oneM M)=addM M (mspM M a (oneM M)) b:=by
  rcases binary_cases M h a with he|ho
  · conv_lhs=>rw [he];unfold doubleM;rw [←mul_addM M h hi]
    exact half_doubleM M h hi hb _
  · conv_lhs=>rw [ho,succ_addM M h hi];unfold doubleM;rw [←mul_addM M h hi]
    exact half_oddM M h hi hb _

theorem lsb_add_evenM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):
    lsbM M (addM M a (doubleM M b))=lsbM M a:=by
  rcases binary_cases M h a with he|ho
  · conv_lhs=>rw [he];unfold doubleM;rw [←mul_addM M h hi]
    conv_rhs=>rw [he]
    rw [lsb_even_allM M h,lsb_even_allM M h]
  · conv_lhs=>rw [ho,succ_addM M h hi];unfold doubleM;rw [←mul_addM M h hi]
    conv_rhs=>rw [ho]
    rw [lsb_oddM M h hi,lsb_oddM M h hi]

theorem shift_add_powM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a y:M.Carrier):∀ j,
    M.le j (lenM M y)→mspM M (addM M a (powM M y)) j=addM M (mspM M a j) (deltaM M y j):=by
  let f:OpenFormula 3:=.imp (.le (.var 0) (len (.var 2)))
    (.eq (ms (add (.var 1) (sh (.var 2) one)) (.var 0)) (add (ms (.var 1) (.var 0)) (ms (sh (.var 2) one) (.var 0))))
  apply open_induction M hi f ![a,y] (fun j=>M.le j (lenM M y)→mspM M (addM M a (powM M y)) j=addM M (mspM M a j) (deltaM M y j))
  · intro j;change (M.le j (value M (len (.var 2)) (extend j ![a,y]))→
      value M (ms (add (.var 1) (sh (.var 2) one)) (.var 0)) (extend j ![a,y])=value M (add (ms (.var 1) (.var 0)) (ms (sh (.var 2) one) (.var 0))) (extend j ![a,y]))↔_
    simp only [value_lenM,value_mspM,value_addM,value_shM,value_oneM];rfl
  · intro _;unfold deltaM;rw [msp_zeroM M h,msp_zeroM M h,msp_zeroM M h]
  · intro j ih hj
    have hl:ltM M j (lenM M y):=(succ_leM M h _ _).mp hj
    rw [msp_nextM M h hi hb,ih hl.1,delta_stepM M h hi hb _ _ hl,half_add_evenM M h hi hb,←msp_nextM M h hi hb]

theorem bit_add_pow_belowM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a y j:M.Carrier)
    (hj:ltM M j (lenM M y)):bitM M (addM M a (powM M y)) j=bitM M a j:=by
  unfold bitM
  rw [bit_model M h,bit_model M h,shift_add_powM M h hi hb _ _ _ hj.1,delta_stepM M h hi hb _ _ hj,lsb_add_evenM M h hi]

theorem insert_pow_endM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a y:M.Carrier)
    (ha:mspM M a (lenM M y)=zeroM M):
    mspM M (addM M a (powM M y)) (lenM M y)=oneM M:=by
  rw [shift_add_powM M h hi hb _ _ _ (le_reflM M h hi _),ha,delta_at_endM M h hi hb,zero_addM M h hi]

theorem shift_end_lt_powM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a y:M.Carrier)
    (ha:mspM M a (lenM M y)=zeroM M):ltM M a (powM M y):=by
  apply shift_lt_implies_ltM M h hi hb a (powM M y) (lenM M y)
  change ltM M (mspM M a (lenM M y)) (deltaM M y (lenM M y))
  rw [ha,delta_at_endM M h hi hb];exact ⟨zero_leM M h _,Ne.symm (one_ne_zero M h)⟩

#print axioms shift_lt_implies_ltM
#print axioms shift_add_powM
#print axioms bit_add_pow_belowM
#print axioms shift_end_lt_powM
end
end ATG.GeoCutPVModelPackShift1103
