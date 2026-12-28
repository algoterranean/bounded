import GeoCutPVModelLift1103
import GeoCutPVSum1099

/-! The actual guarded modular summation code in arbitrary models.
The literal step, cap, and full notation recursion are exact. -/
namespace ATG.GeoCutPVModelSum1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration
open ATG.GeoCutPVSum1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelRecursion1101
open ATG.GeoCutPVModelCompareLoop1101 ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelCorr1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def sumStepM (M:Structure){n:Nat}(f:Code (n+1))(s j b q:M.Carrier)(x:Env M n):M.Carrier:=
  M.func (sumStepG f) (extend s (extend j (extend b (extend q x))))

def sumM (M:Structure){n:Nat}(f:Code (n+1))(c b q:M.Carrier)(x:Env M n):M.Carrier:=
  M.func (sumCodeG f) (extend c (extend b (extend q x)))

theorem sumArg_modelM (M:Structure){n:Nat}(f:Code (n+1))(s j b q:M.Carrier)(x:Env M n):
    value M (sumArg f) (extend s (extend j (extend b (extend q x))))=M.func f (extend j x):=by
  change M.func f _=_;congr 1;funext i;cases i using Fin.cases <;>rfl

theorem sumStep_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(s j b q:M.Carrier)(x:Env M n):
    sumStepM M f s j b q x=if q=zeroM M then zeroM M else
      if ltM M j b then modM M (addM M s (M.func f (extend j x))) q else s:=by
  unfold sumStepM sumStepG
  rw [model_compose M h,chooseT_exactM M h hi,chooseT_exactM M h hi,leT_correctM M h hi hb,
    modTerm_modelM M h,value_addM,sumArg_modelM,value_succM,value_zM]
  change (if q=zeroM M then zeroM M else if (if M.le (succM M j) b then oneM M else zeroM M)=zeroM M then s else
    modM M (addM M s (M.func f (extend j x))) q)=_
  by_cases hq:q=zeroM M
  · rw [if_pos hq,if_pos hq]
  · rw [if_neg hq,if_neg hq]
    by_cases hj:ltM M j b
    · rw [if_pos ((succ_leM M h _ _).mpr hj),if_neg (one_ne_zero M h),if_pos hj]
    · rw [if_neg (fun he=>hj ((succ_leM M h _ _).mp he)),if_pos rfl,if_neg hj]

theorem sum_capM (M:Structure)(h:AxModel M){n:Nat}(f:Code (n+1))(c b q:M.Carrier)(x:Env M n):
    M.le (sumM M f c b q x) q:=by
  have he:=model_notation_bound M h (.compose z) (stepCode (sumStepG f)) (stepCode (sumStepG f)) (.compose (.var 2)) (extend c (extend b (extend q x)))
  rw [model_compose M h] at he;exact he

theorem sum_zeroM (M:Structure)(h:AxModel M){n:Nat}(f:Code (n+1))(b q:M.Carrier)(x:Env M n):
    sumM M f (zeroM M) b q x=zeroM M:=by
  unfold sumM sumCodeG iterCode
  rw [notation_zeroM M h]
  · rw [model_compose M h,value_zM]
  · rw [model_compose M h,model_compose M h,value_zM];exact zero_leM M h _

theorem sumStep_capM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(s j b q:M.Carrier)(x:Env M n)(hs:M.le s q):
    M.le (sumStepM M f s j b q x) q:=by
  rw [sumStep_modelM M h hi hb];split
  · exact zero_leM M h _
  · rename_i hq;split
    · exact (modM_correct M h hi hb _ _ hq).2.1
    · exact hs

theorem sum_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(c b q:M.Carrier)(x:Env M n)(hc:c≠zeroM M):
    sumM M f c b q x=sumStepM M f (sumM M f (mspM M c (oneM M)) b q x) (lenM M (mspM M c (oneM M))) b q x:=by
  let y:=mspM M c (oneM M)
  have hB:=sumStep_capM M h hi hb f _ (lenM M y) b q x (sum_capM M h f y b q x)
  have hstep:M.func (stepCode (sumStepG f)) (extend (sumM M f y b q x) (extend y (extend b (extend q x))))=
    sumStepM M f (sumM M f y b q x) (lenM M y) b q x:=stepCode_model M h _ _ _ _
  rcases binary_cases M h c with he|ho
  · have hy:y≠zeroM M:=by intro hz;apply hc;change c=mulM M (twoM M) y at he;rw [hz,mul_zeroM M h] at he;exact he
    have hg:=notation_evenM M h (.compose z) (stepCode (sumStepG f)) (stepCode (sumStepG f)) (.compose (.var 2)) (extend b (extend q x)) y hy
    change (M.le (M.func (stepCode (sumStepG f)) (extend (sumM M f y b q x) (extend y (extend b (extend q x))))) (M.func (.compose (.var 2)) (extend (mulM M (twoM M) y) (extend b (extend q x))))) →
      sumM M f (mulM M (twoM M) y) b q x=M.func (stepCode (sumStepG f)) (extend (sumM M f y b q x) (extend y (extend b (extend q x)))) at hg
    rw [hstep,model_compose M h] at hg
    calc
      _=sumM M f (mulM M (twoM M) y) b q x:=congrArg (fun u=>sumM M f u b q x) he
      _=_:=hg hB
  · have hg:=notation_oddM M h (.compose z) (stepCode (sumStepG f)) (stepCode (sumStepG f)) (.compose (.var 2)) (extend b (extend q x)) y
    change (M.le (M.func (stepCode (sumStepG f)) (extend (sumM M f y b q x) (extend y (extend b (extend q x))))) (M.func (.compose (.var 2)) (extend (succM M (mulM M (twoM M) y)) (extend b (extend q x))))) →
      sumM M f (succM M (mulM M (twoM M) y)) b q x=M.func (stepCode (sumStepG f)) (extend (sumM M f y b q x) (extend y (extend b (extend q x)))) at hg
    rw [hstep,model_compose M h] at hg
    calc
      _=sumM M f (succM M (mulM M (twoM M) y)) b q x:=congrArg (fun u=>sumM M f u b q x) ho
      _=_:=hg hB

theorem sumT_modelM (M:Structure){n:Nat}(f:Term (n+1))(c b q:Term n)(x:Env M n):
    value M (sumT f c b q) x=sumM M (.compose f) (value M c x) (value M b x) (value M q x) x:=by
  change M.func (sumCodeG (.compose f)) _=_;congr 1;funext i;cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases <;>rfl

#print axioms sumStep_modelM
#print axioms sum_stepM
#print axioms sumT_modelM
end
end ATG.GeoCutPVModelSum1103
