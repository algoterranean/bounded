import GeoCutPVModelRing1102
import GeoCutPVModelCompareClosed1102

/-! Exact general smash length and the actual multiplicative clock. -/
namespace ATG.GeoCutPVModelClockMul1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVIteration
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelCompareLoop1101
open ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelRing1102
noncomputable section
set_option maxHeartbeats 3000000

theorem half_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):mspM M (oneM M) (oneM M)=zeroM M:=by
  have he:=half_oddM M h hi hb (zeroM M)
  rwa [double_zero M h] at he

theorem sh_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):shM M a (zeroM M)=oneM M:=by
  have he:=(sh_stepM M h a (oneM M) (one_ne_zero M h)).2
  rw [half_oneM M h hi hb] at he
  exact mul_cancel_oneM M h hi hb _ _ (sh_one_nonzeroM M h hi hb _) he.symm

/-- Multiplication by the actual represented power sh(a,1) shifts the
length of any nonzero b by |a|. -/
theorem len_mul_powerM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(b:M.Carrier)(hbn:b≠zeroM M):∀ a,
    lenM M (mulM M (shM M a (oneM M)) b)=addM M (lenM M a) (lenM M b):=by
  let p:OpenFormula 2:=.eq (len (mul (sh (.var 0) one) (.var 1))) (add (len (.var 0)) (len (.var 1)))
  apply pind_model M h p ![b] (fun a=>lenM M (mulM M (shM M a (oneM M)) b)=addM M (lenM M a) (lenM M b))
  · intro a;change (value M (len (mul (sh (.var 0) one) (.var 1))) (extend a ![b])=value M (add (len (.var 0)) (len (.var 1))) (extend a ![b]))↔_
    simp only [value_lenM,value_mulM,value_shM,value_oneM,value_addM];rfl
  · rw [sh_zero_oneM M h,one_mulM M h hi,len_zeroM M h,zero_addM M h hi]
  · intro a ih
    by_cases ha:a=zeroM M
    · subst a;rw [sh_zero_oneM M h,one_mulM M h hi,len_zeroM M h,zero_addM M h hi]
    · have hn:mulM M (shM M (mspM M a (oneM M)) (oneM M)) b≠zeroM M:=
        mul_nonzeroM M h hi hb _ _ (sh_one_nonzeroM M h hi hb _) hbn
      rw [(sh_stepM M h a a ha).1,double_mulM M h hi,len_doubleM M h hi hb _ hn,ih,len_stepM M h _ ha,succ_addM M h hi]

/-- The actual general smash symbol has the expected length, including
its zero exponent, derived from the defining recurrences. -/
theorem len_shM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):∀ b,
    lenM M (shM M a b)=succM M (mulM M (lenM M a) (lenM M b)):=by
  let p:OpenFormula 2:=.eq (len (sh (.var 1) (.var 0))) (succ (mul (len (.var 1)) (len (.var 0))))
  apply pind_model M h p ![a] (fun b=>lenM M (shM M a b)=succM M (mulM M (lenM M a) (lenM M b)))
  · intro b;change (value M (len (sh (.var 1) (.var 0))) (extend b ![a])=value M (succ (mul (len (.var 1)) (len (.var 0)))) (extend b ![a]))↔_
    simp only [value_lenM,value_mulM,value_shM,value_succM];rfl
  · rw [sh_zeroM M h hi hb,len_oneM M h hi hb,len_zeroM M h,mul_zeroM M h];rfl
  · intro b ih
    by_cases hbn:b=zeroM M
    · subst b;rw [sh_zeroM M h hi hb,len_oneM M h hi hb,len_zeroM M h,mul_zeroM M h];rfl
    · have hn:shM M a (mspM M b (oneM M))≠zeroM M:=by
        intro he;rw [he,len_zeroM M h] at ih;exact succ_ne_zero M h _ ih.symm
      rw [(sh_stepM M h a b hbn).2,len_mul_powerM M h hi hb _ hn,ih,len_stepM M h _ hbn,mul_succM M h,add_succM M h,add_commM M h hi]

def clockMulM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func clockMul ![a,b]

theorem clockMul_valueM (M:Structure)(h:AxModel M)(a b:M.Carrier):clockMulM M a b=mspM M (shM M a b) (oneM M):=by
  unfold clockMulM clockMul;rw [model_compose M h]
  simp only [value_mspM,value_shM,value_oneM];rfl

theorem sh_nonzeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):shM M a b≠zeroM M:=by
  intro hz;have he:=len_shM M h hi hb a b;rw [hz,len_zeroM M h] at he;exact succ_ne_zero M h _ he.symm

theorem clockMul_lengthM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    lenM M (clockMulM M a b)=mulM M (lenM M a) (lenM M b):=by
  rw [clockMul_valueM M h]
  have h1:=len_stepM M h _ (sh_nonzeroM M h hi hb a b)
  have h2:=len_shM M h hi hb a b
  exact succ_injectiveM M h hi (h1.symm.trans h2)

#print axioms sh_zeroM
#print axioms len_shM
#print axioms clockMul_lengthM
end
end ATG.GeoCutPVModelClockMul1102
