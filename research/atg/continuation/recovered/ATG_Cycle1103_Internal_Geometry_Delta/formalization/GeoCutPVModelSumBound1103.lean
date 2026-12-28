import GeoCutPVModelSum1103

/-! The actual guarded sum has its ordinary length-times-entry bound even
before an unmoddedness hypothesis. When the modulus exceeds the full
guarded bound, every active step is the exact ordinary addition. -/
namespace ATG.GeoCutPVModelSumBound1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.GeoCutPVSum1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelCompareLoop1101 ATG.GeoCutPVModelRing1102 ATG.GeoCutPVModelDivision1102
open ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelSum1103 ATG.GeoCutPVModelForall1102
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem add_monoM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b c d:M.Carrier}
    (hab:M.le a b)(hcd:M.le c d):M.le (addM M a c) (addM M b d):=by
  have h1: M.le (addM M a c) (addM M b c):=(add_order_cancel_rightM M h hi _ _ _).mpr hab
  have h2: M.le (addM M b c) (addM M b d):=by rw [add_commM M h hi b c,add_commM M h hi b d];exact (add_order_cancel_rightM M h hi _ _ _).mpr hcd
  exact le_transM M h hi hb _ _ h2 _ h1

theorem mod_leM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a q:M.Carrier)(hq:q≠zeroM M):M.le (modM M a q) a:=by
  have he:= (modM_correct M h hi hb a q hq).1
  have hg:=add_ge_left M h hi (modM M a q) (mulM M (divM M a q) q)
  rwa [he] at hg

theorem mod_smallM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a q:M.Carrier)(hq:q≠zeroM M)(ha:ltM M a q):
    modM M a q=a:=by
  have he:=(div_mod_decompM M h hi hb q (zeroM M) a hq ha).2
  rwa [zero_mulM M h hi,zero_addM M h hi] at he

theorem sum_length_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(x:Env M n)(b q B:M.Carrier)
    (hf:∀ j,ltM M j b→M.le (M.func f (extend j x)) B):∀ c,M.le (sumM M f c b q x) (mulM M (lenM M c) B):=by
  -- Avoid any encoding trick: the literal variables are [clock,B,b,q,x].
  let σ:Fin (n+3)→Term (n+4):=Fin.cases (.var 0) (fun j=>.var j.succ.succ)
  let t':Term (n+4):=.app (sumCodeG f) σ
  let F:OpenFormula (n+4):=.le t' (mul (len (.var 0)) (.var 1))
  apply pind_model M h F (extend B (extend b (extend q x))) (fun c=>M.le (sumM M f c b q x) (mulM M (lenM M c) B))
  · intro c
    change M.le (value M t' (extend c (extend B (extend b (extend q x))))) (value M (mul (len (.var 0)) (.var 1)) (extend c (extend B (extend b (extend q x)))))↔_
    have ht:value M t' (extend c (extend B (extend b (extend q x))))=sumM M f c b q x:=by
      change M.func (sumCodeG f) _=_;congr 1;funext i;cases i using Fin.cases <;>rfl
    rw [ht,value_mulM,value_lenM];rfl
  · rw [sum_zeroM M h];exact zero_leM M h _
  · intro c ih
    by_cases hc:c=zeroM M
    · subst c;rw [sum_zeroM M h];exact zero_leM M h _
    · let y:=ATG.GeoCutPVModelArith1101.mspM M c (oneM M)
      rw [sum_stepM M h hi hb f c b q x hc,sumStep_modelM M h hi hb,len_stepM M h _ hc,mul_succ_leftM M h hi]
      change M.le (if q=zeroM M then zeroM M else if ltM M (lenM M y) b then modM M (addM M (sumM M f y b q x) (M.func f (extend (lenM M y) x))) q else sumM M f y b q x)
        (addM M (mulM M (lenM M y) B) B)
      split
      · exact zero_leM M h _
      · rename_i hq;split
        · rename_i hj
          exact le_transM M h hi hb _ _ (add_monoM M h hi hb ih (hf _ hj)) _ (mod_leM M h hi hb _ _ hq)
        · exact le_transM M h hi hb _ _ (add_ge_left M h hi _ _) _ ih

theorem sum_active_unmoddedM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(x:Env M n)(c b q B:M.Carrier)
    (hc:c≠zeroM M)(hq:q≠zeroM M)
    (hf:∀ j,ltM M j b→M.le (M.func f (extend j x)) B)
    (hcap:ltM M (mulM M b B) q)
    (hj:ltM M (lenM M (mspM M c (oneM M))) b):
    sumM M f c b q x=addM M (sumM M f (mspM M c (oneM M)) b q x) (M.func f (extend (lenM M (mspM M c (oneM M))) x)):=by
  let y:=mspM M c (oneM M)
  rw [sum_stepM M h hi hb f c b q x hc,sumStep_modelM M h hi hb,if_neg hq,if_pos hj]
  have hs:=sum_length_boundM M h hi hb f x b q B hf y
  have ha:=add_monoM M h hi hb hs (hf _ hj)
  rw [←mul_succ_leftM M h hi] at ha
  have hle:=mul_mono_rightM M h hi hb B ((succ_leM M h _ _).mpr hj)
  exact mod_smallM M h hi hb _ _ hq (le_lt_transM M h hi hb (le_transM M h hi hb _ _ hle _ ha) hcap)

#print axioms sum_length_boundM
#print axioms sum_active_unmoddedM
end
end ATG.GeoCutPVModelSumBound1103
