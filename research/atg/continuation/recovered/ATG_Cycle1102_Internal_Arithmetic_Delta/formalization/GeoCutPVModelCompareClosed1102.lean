import GeoCutPVModelClockArith1102

/-! The actual clockAdd, leCode and eqCode, in arbitrary indicated
binary-PV arithmetic models. This closes the entire comparison interface
from C1101 without adding a true universal assumption. -/
namespace ATG.GeoCutPVModelCompareClosed1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVIteration ATG.BinaryPVCompare
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareLoop1101
open ATG.GeoCutPVModelClockArith1102
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def clockAddM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func clockAdd ![a,b]

theorem clockAdd_valueM (M:Structure)(h:AxModel M)(a b:M.Carrier):clockAddM M a b=
    mspM M (mulM M (shM M a (oneM M)) (shM M b (oneM M))) (oneM M):=by
  unfold clockAddM clockAdd;rw [model_compose M h]
  simp only [value_mspM,value_mulM,value_shM,value_oneM];rfl

theorem clockAdd_lengthM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    lenM M (clockAddM M a b)=addM M (lenM M a) (lenM M b):=by
  rw [clockAdd_valueM M h]
  let p:=mulM M (shM M a (oneM M)) (shM M b (oneM M))
  have he:lenM M p=succM M (addM M (lenM M a) (lenM M b)):=len_power_productM M h hi hb a b
  have hp:p≠zeroM M:=by intro hz;rw [hz,len_zeroM M h] at he;exact succ_ne_zero M h _ he.symm
  have hlen:=len_stepM M h p hp
  exact succ_injectiveM M h hi (hlen.symm.trans he)

theorem leCode_flagM (M:Structure)(h:AxModel M)(a b:M.Carrier):M.func leCode ![a,b]=flagM M (clockAddM M a b) a b:=by
  unfold leCode;rw [model_compose M h]
  change M.func leLoop _=_;congr 1;funext j;fin_cases j
  · change M.func clockAdd _=M.func clockAdd _;congr 1;funext i;fin_cases i <;>rfl
  · rfl
  · rfl

theorem leCode_correctM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    M.func leCode ![a,b]=if M.le a b then oneM M else zeroM M:=by
  rw [leCode_flagM M h]
  have hl:=clockAdd_lengthM M h hi hb a b
  have ha:M.le (lenM M a) (lenM M (clockAddM M a b)):=by rw [hl];exact add_ge_left M h hi _ _
  have hba:M.le (lenM M b) (lenM M (clockAddM M a b)):=by rw [hl];exact add_ge_right M h hi _ _
  have he:=comparison_flag_correct M h hi hb (clockAddM M a b) a b ha hba
  by_cases hle:M.le a b
  · rw [if_pos hle];exact he.mpr hle
  · rw [if_neg hle]
    rcases flag_booleanM M h hi hb (clockAddM M a b) a b with hz|h1
    · exact hz
    · exact (hle (he.mp h1)).elim

theorem eqCode_correctM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    M.func eqCode ![a,b]=if a=b then oneM M else zeroM M:=by
  unfold eqCode;rw [model_compose M h,value_mulM]
  have hea:value M (leT (.var 0) (.var 1)) ![a,b]=M.func leCode ![a,b]:=by
    change M.func leCode _=_;congr 1;funext i;fin_cases i <;>rfl
  have heb:value M (leT (.var 1) (.var 0)) ![a,b]=M.func leCode ![b,a]:=by
    change M.func leCode _=_;congr 1;funext i;fin_cases i <;>rfl
  rw [hea,heb]
  rw [leCode_correctM M h hi hb,leCode_correctM M h hi hb]
  by_cases he:a=b
  · subst b;rw [if_pos (le_reflM M h hi _),if_pos rfl,mul_oneM M h hi]
  · rw [if_neg he]
    by_cases hab:M.le a b
    · have hn:¬M.le b a:=fun hba=>he (le_antisymmM M h hi hb _ _ hab hba)
      rw [if_pos hab,if_neg hn,mul_zeroM M h]
    · rw [if_neg hab,zero_mulM M h hi]

theorem leT_correctM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(a b:Term n)(x:Env M n):
    value M (leT a b) x=if M.le (value M a x) (value M b x) then oneM M else zeroM M:=by
  have he:value M (leT a b) x=M.func leCode ![value M a x,value M b x]:=by
    change M.func leCode _=_;congr 1;funext i;fin_cases i <;>rfl
  rw [he,leCode_correctM M h hi hb]

theorem eqT_correctM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(a b:Term n)(x:Env M n):
    value M (eqT a b) x=if value M a x=value M b x then oneM M else zeroM M:=by
  have he:value M (eqT a b) x=M.func eqCode ![value M a x,value M b x]:=by
    change M.func eqCode _=_;congr 1;funext i;fin_cases i <;>rfl
  rw [he,eqCode_correctM M h hi hb]

#print axioms clockAdd_lengthM
#print axioms leCode_correctM
#print axioms eqCode_correctM
end
end ATG.GeoCutPVModelCompareClosed1102
