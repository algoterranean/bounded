import GeoCutPVModelClockArith1102

/-! Elementary multiplication identities and positive cancellation within
actual PV axiom models with ordinary open and one-block induction. -/
namespace ATG.GeoCutPVModelRing1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelClockArith1102
noncomputable section
set_option maxHeartbeats 3000000

theorem mul_succ_leftM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):∀ b,
    mulM M (succM M a) b=addM M (mulM M a b) b:=by
  let p:OpenFormula 2:=.eq (mul (succ (.var 1)) (.var 0)) (add (mul (.var 1) (.var 0)) (.var 0))
  apply open_induction M hi p ![a] (fun b=>mulM M (succM M a) b=addM M (mulM M a b) b)
  · intro b;change (value M (mul (succ (.var 1)) (.var 0)) (extend b ![a])=value M (add (mul (.var 1) (.var 0)) (.var 0)) (extend b ![a]))↔_
    simp only [value_mulM,value_succM,value_addM];rfl
  · rw [mul_zeroM M h,mul_zeroM M h,add_zeroM M h]
  · intro b ih
    rw [mul_succM M h,mul_succM M h,ih,add_succM M h,add_succM M h]
    rw [add_assocM M h hi,add_assocM M h hi,add_commM M h hi b a]

theorem mul_commM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):∀ b,mulM M a b=mulM M b a:=by
  let p:OpenFormula 2:=.eq (mul (.var 1) (.var 0)) (mul (.var 0) (.var 1))
  apply open_induction M hi p ![a] (fun b=>mulM M a b=mulM M b a)
  · intro b;change (value M (mul (.var 1) (.var 0)) (extend b ![a])=value M (mul (.var 0) (.var 1)) (extend b ![a]))↔_
    simp only [value_mulM];rfl
  · rw [mul_zeroM M h,zero_mulM M h hi]
  · intro b ih;rw [mul_succM M h,mul_succ_leftM M h hi,ih]

theorem one_mulM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):mulM M (oneM M) a=a:=by
  rw [mul_commM M h hi,mul_oneM M h hi]

theorem double_mulM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):
    mulM M (ATG.GeoCutPVModelDouble1101.doubleM M a) b=ATG.GeoCutPVModelDouble1101.doubleM M (mulM M a b):=by
  rw [mul_commM M h hi,mul_doubleM M h hi,mul_commM M h hi]

theorem mul_assocM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):∀ c,
    mulM M (mulM M a b) c=mulM M a (mulM M b c):=by
  let p:OpenFormula 3:=.eq (mul (mul (.var 1) (.var 2)) (.var 0)) (mul (.var 1) (mul (.var 2) (.var 0)))
  apply open_induction M hi p ![a,b] (fun c=>mulM M (mulM M a b) c=mulM M a (mulM M b c))
  · intro c;change (value M (mul (mul (.var 1) (.var 2)) (.var 0)) (extend c ![a,b])=value M (mul (.var 1) (mul (.var 2) (.var 0))) (extend c ![a,b]))↔_
    simp only [value_mulM];rfl
  · rw [mul_zeroM M h,mul_zeroM M h,mul_zeroM M h a]
  · intro c ih;rw [mul_succM M h,mul_succM M h,mul_addM M h hi,ih]

theorem mul_nonzeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (a b:M.Carrier)(ha:a≠zeroM M)(hbn:b≠zeroM M):mulM M a b≠zeroM M:=by
  intro he
  rcases predecessorM M h hi hb b with hz|⟨c,_,hc⟩
  · exact hbn hz
  · rw [←hc,mul_succM M h] at he
    have hp:=add_ge_right M h hi (mulM M a c) a
    rw [he] at hp;exact ha (le_zero_eq M h hi _ hp)

theorem mul_cancel_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (a b:M.Carrier)(ha:a≠zeroM M)(he:mulM M a b=a):b=oneM M:=by
  rcases predecessorM M h hi hb b with hz|⟨c,_,hc⟩
  · rw [hz,mul_zeroM M h] at he;exact (ha he.symm).elim
  · by_cases hz:c=zeroM M
    · rw [←hc,hz];rfl
    · have hn:=mul_nonzeroM M h hi hb a c ha hz
      rw [←hc,mul_succM M h,mul_commM M h hi] at he
      have hg: a≠addM M a (mulM M c a):=(add_pos_right M h hi hb _ _ (mul_nonzeroM M h hi hb c a hz ha)).2
      rw [add_commM M h hi] at he
      exact (hg he.symm).elim

#print axioms mul_commM
#print axioms mul_assocM
#print axioms mul_cancel_oneM
end
end ATG.GeoCutPVModelRing1102
