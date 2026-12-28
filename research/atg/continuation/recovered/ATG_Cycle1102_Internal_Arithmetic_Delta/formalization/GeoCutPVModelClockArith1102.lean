import GeoCutPVModelCompareLoop1101

/-! Exact multiplication and smash power lengths for the *actual* formed
arithmetic in arbitrary PV models with the indicated bounded induction.
No appeal to a standard-number representation. -/
namespace ATG.GeoCutPVModelClockArith1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelCompareLoop1101
noncomputable section
set_option maxHeartbeats 3000000

theorem mul_addM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):∀ c,
    mulM M a (addM M b c)=addM M (mulM M a b) (mulM M a c):=by
  let p:OpenFormula 3:=.eq (mul (.var 1) (add (.var 2) (.var 0))) (add (mul (.var 1) (.var 2)) (mul (.var 1) (.var 0)))
  apply open_induction M hi p ![a,b] (fun c=>mulM M a (addM M b c)=addM M (mulM M a b) (mulM M a c))
  · intro c;change (value M (mul (.var 1) (add (.var 2) (.var 0))) (extend c ![a,b])=value M (add (mul (.var 1) (.var 2)) (mul (.var 1) (.var 0))) (extend c ![a,b]))↔_
    simp only [value_addM,value_mulM];rfl
  · rw [add_zeroM M h,mul_zeroM M h,add_zeroM M h]
  · intro c ih
    rw [add_succM M h,mul_succM M h,mul_succM M h,ih,add_assocM M h hi]

theorem double_addM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):∀ a,doubleM M a=addM M a a:=by
  let p:OpenFormula 1:=.eq (mul two (.var 0)) (add (.var 0) (.var 0))
  apply open_induction M hi p Fin.elim0 (fun a=>doubleM M a=addM M a a)
  · intro a;change (value M (mul two (.var 0)) (extend a Fin.elim0)=value M (add (.var 0) (.var 0)) (extend a Fin.elim0))↔_
    rw [value_mulM,value_twoM,value_addM];rfl
  · rw [double_zero M h,add_zeroM M h]
  · intro a ih;rw [double_succ M h,add_succM M h,succ_addM M h hi,ih]

theorem mul_doubleM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):
    mulM M a (doubleM M b)=doubleM M (mulM M a b):=by
  rw [double_addM M h hi b,mul_addM M h hi,double_addM M h hi]

theorem half_doubleM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    mspM M (doubleM M a) (oneM M)=a:=by
  apply binary_unique M h hi hb (doubleM M a)
  · exact binary_cases M h _
  · exact Or.inl rfl

theorem half_oddM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    mspM M (succM M (doubleM M a)) (oneM M)=a:=by
  apply binary_unique M h hi hb (succM M (doubleM M a))
  · exact binary_cases M h _
  · exact Or.inr rfl

theorem double_nonzeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier)(ha:a≠zeroM M):
    doubleM M a≠zeroM M:=by
  intro hd;apply ha;apply double_injective M h hi hb;rw [hd,double_zero M h]

theorem len_doubleM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier)(ha:a≠zeroM M):
    lenM M (doubleM M a)=succM M (lenM M a):=by
  rw [len_stepM M h _ (double_nonzeroM M h hi hb _ ha),half_doubleM M h hi hb]

theorem len_oddM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    lenM M (succM M (doubleM M a))=succM M (lenM M a):=by
  rw [len_stepM M h _ (succ_ne_zero M h _),half_oddM M h hi hb]

theorem len_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):lenM M (oneM M)=oneM M:=by
  have he:=len_oddM M h hi hb (zeroM M)
  rwa [double_zero M h,len_zeroM M h] at he

theorem sh_zero_oneM (M:Structure)(h:AxModel M):shM M (zeroM M) (oneM M)=oneM M:=by
  have hp:=h _ (.base (.eq (sh z one) one) (by simp [basic12])) ![zeroM M,zeroM M]
  change value M (sh z one) _=value M one _ at hp
  simp only [value_shM,value_zM,value_oneM] at hp;exact hp

theorem sh_stepM (M:Structure)(h:AxModel M)(a b:M.Carrier)(hb:b≠zeroM M):
    shM M b (oneM M)=doubleM M (shM M (mspM M b (oneM M)) (oneM M))∧
    shM M a b=mulM M (shM M a (oneM M)) (shM M a (mspM M b (oneM M))):=by
  have hp:=h _ (.base (.imp (.not (.eq x z))
    (.and (.eq (sh x one) (mul two (sh (ms x one) one))) (.eq (sh y x) (mul (sh y one) (sh y (ms x one)))))) (by simp [basic12])) ![b,a]
  change (value M x ![b,a]≠value M z ![b,a])→
    (value M (sh x one) ![b,a]=value M (mul two (sh (ms x one) one)) ![b,a]∧
     value M (sh y x) ![b,a]=value M (mul (sh y one) (sh y (ms x one))) ![b,a]) at hp
  simp only [value_shM,value_oneM,value_twoM,value_mulM,value_mspM,value_zM] at hp
  exact hp hb

/-- The particular power sh(a,1) has exactly one more bit than a. -/
theorem len_sh_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    ∀ a,lenM M (shM M a (oneM M))=succM M (lenM M a):=by
  let p:OpenFormula 1:=.eq (len (sh (.var 0) one)) (succ (len (.var 0)))
  apply pind_model M h p Fin.elim0 (fun a=>lenM M (shM M a (oneM M))=succM M (lenM M a))
  · intro a;change (value M (len (sh (.var 0) one)) (extend a Fin.elim0)=value M (succ (len (.var 0))) (extend a Fin.elim0))↔_
    rw [value_lenM,value_shM,value_oneM,value_succM,value_lenM];rfl
  · rw [sh_zero_oneM M h,len_oneM M h hi hb,len_zeroM M h];rfl
  · intro a ih
    by_cases ha:a=zeroM M
    · subst a;rw [sh_zero_oneM M h,len_oneM M h hi hb,len_zeroM M h];rfl
    · have hv:shM M (mspM M a (oneM M)) (oneM M)≠zeroM M:=by
        intro he;rw [he,len_zeroM M h] at ih;exact succ_ne_zero M h _ ih.symm
      rw [(sh_stepM M h a a ha).1,len_doubleM M h hi hb _ hv,ih,len_stepM M h a ha]

theorem sh_one_nonzeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    shM M a (oneM M)≠zeroM M:=by
  intro he;have hl:=len_sh_oneM M h hi hb a;rw [he,len_zeroM M h] at hl;exact succ_ne_zero M h _ hl.symm

/-- The actual product of the two smash powers used by clockAdd has the
sum of operand lengths plus one bit in every indicated arithmetic model. -/
theorem len_power_productM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):∀ b,
    lenM M (mulM M (shM M a (oneM M)) (shM M b (oneM M)))=succM M (addM M (lenM M a) (lenM M b)):=by
  let p:OpenFormula 2:=.eq (len (mul (sh (.var 1) one) (sh (.var 0) one))) (succ (add (len (.var 1)) (len (.var 0))))
  apply pind_model M h p ![a] (fun b=>lenM M (mulM M (shM M a (oneM M)) (shM M b (oneM M)))=succM M (addM M (lenM M a) (lenM M b)))
  · intro b;change (value M (len (mul (sh (.var 1) one) (sh (.var 0) one))) (extend b ![a])=value M (succ (add (len (.var 1)) (len (.var 0)))) (extend b ![a]))↔_
    simp only [value_lenM,value_mulM,value_shM,value_oneM,value_succM,value_addM];rfl
  · rw [sh_zero_oneM M h,mul_oneM M h hi,len_sh_oneM M h hi hb,len_zeroM M h,add_zeroM M h]
  · intro b ih
    by_cases he:b=zeroM M
    · subst b;rw [sh_zero_oneM M h,mul_oneM M h hi,len_sh_oneM M h hi hb,len_zeroM M h,add_zeroM M h]
    · have hn:mulM M (shM M a (oneM M)) (shM M (mspM M b (oneM M)) (oneM M))≠zeroM M:=by
        intro hz;rw [hz,len_zeroM M h] at ih;exact succ_ne_zero M h _ ih.symm
      rw [(sh_stepM M h a b he).1,mul_doubleM M h hi,len_doubleM M h hi hb _ hn,ih,len_stepM M h b he,add_succM M h]

#print axioms mul_addM
#print axioms len_sh_oneM
#print axioms len_power_productM
end
end ATG.GeoCutPVModelClockArith1102
