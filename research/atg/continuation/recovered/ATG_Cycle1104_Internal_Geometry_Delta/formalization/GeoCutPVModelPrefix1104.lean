import GeoCutPVModelBest1104
import GeoCutPVModelSumBound1103

/-! A prefix clock obtained using actual MSP and subtraction, not an
unrepresented exponential. Prefix lengths and literal sum recurrences
hold even at nonstandard lengths. -/
namespace ATG.GeoCutPVModelPrefix1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoSISPVArithmetic1096 ATG.GeoCutPVSum1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelPowerShift1102 ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelDigits1103
open ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelSum1103 ATG.GeoCutPVModelSumBound1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def prefixClockT {n:Nat}(a k:Term n):Term n:=ms a (.app subCode ![len a,k])
def prefixClockM (M:Structure)(a k:M.Carrier):M.Carrier:=mspM M a (subM M (lenM M a) k)

theorem prefixClockTermM (M:Structure){n:Nat}(a k:Term n)(x:Env M n):
    value M (prefixClockT a k) x=prefixClockM M (value M a x) (value M k x):=by
  unfold prefixClockT prefixClockM;rw [value_mspM]
  congr 1
  change M.func subCode _=M.func subCode _
  congr 1;funext i;fin_cases i
  · exact value_lenM M _ _
  · rfl

theorem prefixClock_lenM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a k:M.Carrier)(hk:M.le k (lenM M a)):
    lenM M (prefixClockM M a k)=k:=by
  let d:=subM M (lenM M a) k
  have hd:addM M d k=lenM M a:=subM_correct M h hi hb _ _ hk
  by_cases h0:k=zeroM M
  · unfold prefixClockM;change lenM M (mspM M a d)=k
    rw [h0,add_zeroM M h] at hd
    rw [hd,msp_after_lenM M h hi hb _ _ (le_reflM M h hi _),len_zeroM M h,h0]
  · have hdl:ltM M d (lenM M a):=by rw [←hd];exact add_pos_right M h hi hb _ _ h0
    have hn:=shift_before_length_nonzeroM M h hi hb a d hdl
    have he:=len_shift_sumM M h hi hb a d hn
    rw [←hd,add_commM M h hi d _,add_commM M h hi d k] at he
    exact add_cancelM M h hi hb _ _ _ he

theorem prefixClock_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    prefixClockM M a (zeroM M)=zeroM M:=
  (len_zero_iff M h _).mp (prefixClock_lenM M h hi hb a _ (zero_leM M h _))

theorem prefixClock_fullM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    prefixClockM M a (lenM M a)=a:=by
  have he:=subM_correct M h hi hb (lenM M a) (lenM M a) (le_reflM M h hi _)
  have hd:subM M (lenM M a) (lenM M a)=zeroM M:=add_cancelM M h hi hb _ _ _ (he.trans (zero_addM M h hi _).symm)
  unfold prefixClockM;rw [hd,msp_zeroM M h]

theorem prefixClock_parentM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a k:M.Carrier)(hk:ltM M k (lenM M a)):
    mspM M (prefixClockM M a (succM M k)) (oneM M)=prefixClockM M a k:=by
  have hd:=subM_correct M h hi hb (lenM M a) k hk.1
  have hd':=subM_correct M h hi hb (lenM M a) (succM M k) ((succ_leM M h _ _).mpr hk)
  rw [add_succM M h,←succ_addM M h hi] at hd'
  have H:subM M (lenM M a) k=succM M (subM M (lenM M a) (succM M k)):=add_cancelM M h hi hb _ _ _ (hd.trans hd'.symm)
  unfold prefixClockM;rw [H, msp_nextM M h hi hb]

def sumPrefM (M:Structure){n:Nat}(f:Code (n+1))(a b q k:M.Carrier)(x:Env M n):M.Carrier:=
  sumM M f (prefixClockM M a k) b q x

def sumPrefCode {n:Nat}(f:Code (n+1)):Code (n+4):=.compose
  (.app (sumCodeG f) (Fin.cases (prefixClockT (.var 1) (.var 0)) (fun j=>.var j.succ.succ)))

theorem sumPrefCode_modelM (M:Structure)(h:AxModel M){n:Nat}(f:Code (n+1))(a b q k:M.Carrier)(x:Env M n):
    M.func (sumPrefCode f) (extend k (extend a (extend b (extend q x))))=sumPrefM M f a b q k x:=by
  unfold sumPrefCode sumPrefM sumM
  rw [model_compose M h]
  change M.func (sumCodeG f) _=_;congr 1;funext i;cases i using Fin.cases
  · exact prefixClockTermM M _ _ _
  · rfl

theorem sumPref_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(a b q:M.Carrier)(x:Env M n):
    sumPrefM M f a b q (zeroM M) x=zeroM M:=by
  unfold sumPrefM;rw [prefixClock_zeroM M h hi hb,sum_zeroM M h]

theorem sumPref_fullM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(a b q:M.Carrier)(x:Env M n):
    sumPrefM M f a b q (lenM M a) x=sumM M f a b q x:=by
  unfold sumPrefM;rw [prefixClock_fullM M h hi hb]

theorem sumPref_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(a b q B k:M.Carrier)(x:Env M n)
    (hk:ltM M k (lenM M a))(hq:q≠zeroM M)
    (hf:∀ j,ltM M j b→M.le (M.func f (extend j x)) B)(hcap:ltM M (mulM M b B) q):
    sumPrefM M f a b q (succM M k) x=
      if ltM M k b then addM M (sumPrefM M f a b q k x) (M.func f (extend k x)) else sumPrefM M f a b q k x:=by
  let c:=prefixClockM M a (succM M k)
  have hlen:lenM M c=succM M k:=prefixClock_lenM M h hi hb a _ ((succ_leM M h _ _).mpr hk)
  have hc:c≠zeroM M:=fun he=>by rw [he,len_zeroM M h] at hlen;exact succ_ne_zero M h _ hlen.symm
  have hp:=prefixClock_parentM M h hi hb a k hk
  have hl:lenM M (mspM M c (oneM M))=k:=by change lenM M (mspM M (prefixClockM M a (succM M k)) (oneM M))=k;rw [hp];exact prefixClock_lenM M h hi hb _ _ hk.1
  change sumM M f c b q x=_
  by_cases he:ltM M k b
  · rw [sum_active_unmoddedM M h hi hb f x c b q B hc hq hf hcap (by rw [hl];exact he),hl,if_pos he]
    change addM M (sumM M f (mspM M (prefixClockM M a (succM M k)) (oneM M)) b q x) _=_
    rw [hp];rfl
  · rw [sum_stepM M h hi hb f c b q x hc,sumStep_modelM M h hi hb,if_neg hq,hl,if_neg he,if_neg he]
    change sumM M f (mspM M (prefixClockM M a (succM M k)) (oneM M)) b q x=_
    rw [hp];rfl

#print axioms prefixClock_lenM
#print axioms prefixClock_parentM
#print axioms sumPref_stepM
end
end ATG.GeoCutPVModelPrefix1104
