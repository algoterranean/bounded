import GeoCutPVModelClockMul1102

/-! Exact halving of the represented input-length power, needed by the
actual bisection witness code used for subtraction and division. -/
namespace ATG.GeoCutPVModelPowerShift1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelCompareLoop1101
open ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelClockMul1102
open ATG.GeoCutPVModelCompareInvariant1101
noncomputable section
set_option maxHeartbeats 3000000

def powM (M:Structure)(y:M.Carrier):M.Carrier:=shM M y (oneM M)
def deltaM (M:Structure)(y j:M.Carrier):M.Carrier:=mspM M (powM M y) j

theorem shift_zero_implies_lengthM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):∀ j,
    mspM M a j=zeroM M→M.le (lenM M a) j:=by
  let p:OpenFormula 2:=.imp (.eq (ms (.var 1) (.var 0)) z) (.le (len (.var 1)) (.var 0))
  apply open_induction M hi p ![a] (fun j=>mspM M a j=zeroM M→M.le (lenM M a) j)
  · intro j;change (value M (ms (.var 1) (.var 0)) (extend j ![a])=value M z (extend j ![a])→M.le (value M (len (.var 1)) (extend j ![a])) j)↔_
    rw [value_mspM,value_zM,value_lenM];rfl
  · intro hz;rw [msp_zeroM M h] at hz;rw [hz,len_zeroM M h];exact le_reflM M h hi _
  · intro j ih hz
    by_cases he:mspM M a j=zeroM M
    · exact right_mono M h hi j _ (ih he)
    · have hl:=len_stepM M h _ he
      rw [←msp_nextM M h hi hb,hz,len_zeroM M h] at hl
      have hsum:=len_shift_sumM M h hi hb a j he
      rw [hl] at hsum
      change addM M j (succM M (zeroM M))=lenM M a at hsum
      rw [add_succM M h,add_zeroM M h] at hsum
      rw [←hsum];exact le_reflM M h hi _

theorem shift_before_length_nonzeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a j:M.Carrier)
    (hj:ltM M j (lenM M a)):mspM M a j≠zeroM M:=by
  intro hz;exact lt_not_reverse M h hi hb hj (shift_zero_implies_lengthM M h hi hb _ _ hz)

theorem pow_shiftM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(y:M.Carrier):∀ j,
    M.le j (lenM M y)→deltaM M y j=powM M (mspM M y j):=by
  let p:OpenFormula 2:=.imp (.le (.var 0) (len (.var 1)))
    (.eq (ms (sh (.var 1) one) (.var 0)) (sh (ms (.var 1) (.var 0)) one))
  apply open_induction M hi p ![y] (fun j=>M.le j (lenM M y)→deltaM M y j=powM M (mspM M y j))
  · intro j;change (M.le j (value M (len (.var 1)) (extend j ![y]))→value M (ms (sh (.var 1) one) (.var 0)) (extend j ![y])=value M (sh (ms (.var 1) (.var 0)) one) (extend j ![y]))↔_
    simp only [value_lenM,value_mspM,value_shM,value_oneM];rfl
  · intro _;unfold deltaM;rw [msp_zeroM M h,msp_zeroM M h]
  · intro j ih hj
    have hj':ltM M j (lenM M y):=(succ_leM M h _ _).mp hj
    have hn:=shift_before_length_nonzeroM M h hi hb _ _ hj'
    have hshift:=ih hj'.1
    unfold deltaM at hshift ⊢
    rw [msp_nextM M h hi hb,hshift]
    have he:= (sh_stepM M h y (mspM M y j) hn).1
    change powM M (mspM M y j)=doubleM M (powM M (mspM M (mspM M y j) (oneM M))) at he
    rw [he,half_doubleM M h hi hb,←msp_nextM M h hi hb y j]

theorem delta_at_endM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(y:M.Carrier):
    deltaM M y (lenM M y)=oneM M:=by
  rw [pow_shiftM M h hi hb _ _ (le_reflM M h hi _),msp_after_lenM M h hi hb _ _ (le_reflM M h hi _)]
  exact sh_zero_oneM M h

theorem delta_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(y j:M.Carrier)
    (hj:ltM M j (lenM M y)):deltaM M y j=doubleM M (deltaM M y (succM M j)):=by
  have hn:=shift_before_length_nonzeroM M h hi hb _ _ hj
  rw [pow_shiftM M h hi hb _ _ hj.1,pow_shiftM M h hi hb _ _ ((succ_leM M h _ _).mpr hj)]
  have he:=(sh_stepM M h y (mspM M y j) hn).1
  change powM M (mspM M y j)=doubleM M (powM M (mspM M (mspM M y j) (oneM M))) at he
  rwa [←msp_nextM M h hi hb y j] at he

theorem pow_dominatesM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):∀ y,ltM M y (powM M y):=by
  let p:OpenFormula 1:=.and (.le (.var 0) (sh (.var 0) one)) (.not (.eq (.var 0) (sh (.var 0) one)))
  apply pind_model M h p Fin.elim0 (fun y=>ltM M y (powM M y))
  · intro y;change (M.le y (value M (sh (.var 0) one) (extend y Fin.elim0))∧y≠value M (sh (.var 0) one) (extend y Fin.elim0))↔_
    rw [value_shM,value_oneM];rfl
  · unfold powM;rw [sh_zero_oneM M h];exact lt_succ_self M h hi _
  · intro y ih
    by_cases hy:y=zeroM M
    · subst y;unfold powM;rw [sh_zero_oneM M h];exact lt_succ_self M h hi _
    · have he:powM M y=doubleM M (powM M (mspM M y (oneM M))):=(sh_stepM M h y y hy).1
      have hs:=double_strict M h hi hb ih.1 ih.2
      have h1:ltM M (succM M (doubleM M (mspM M y (oneM M)))) (powM M y):=by
        rw [he];exact (succ_leM M h _ _).mp hs
      rcases binary_cases M h y with h0|h1'
      · have hh:= (succ_leM M h _ _).mp h1.1
        change y=doubleM M (mspM M y (oneM M)) at h0
        change ltM M y (powM M y)
        rwa [←h0] at hh
      · change y=succM M (doubleM M (mspM M y (oneM M))) at h1'
        rwa [←h1'] at h1

#print axioms pow_shiftM
#print axioms delta_at_endM
#print axioms delta_stepM
#print axioms pow_dominatesM
end
end ATG.GeoCutPVModelPowerShift1102
