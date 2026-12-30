import GeoCutPVModelPackShift1103
import BinaryPVComprehension

/-! The literal packedCode under its original binary-notation cap.
The invariant is that shifting the packed result by the clock length yields
zero. Each inserted bit stays within the actual next cap. -/
namespace ATG.GeoCutPVModelPacked1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVGrammarBits
open ATG.BinaryPVComprehension
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelRecursion1101
open ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelClockMul1102 ATG.GeoCutPVModelPowerShift1102 ATG.GeoCutPVModelPackShift1103
open ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelCompareLoop1101
noncomputable section
set_option maxHeartbeats 4000000

def packM (M:Structure){n:Nat}(p:Code (n+1))(c:M.Carrier)(x:Env M n):M.Carrier:=M.func (packedCode p) (extend c x)

def packStepM (M:Structure){n:Nat}(p:Code (n+1))(s c:M.Carrier)(x:Env M n):M.Carrier:=
  addM M s (mulM M (M.func p (extend (lenM M c) x)) (powM M c))

theorem packedStep_modelM (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(s c:M.Carrier)(x:Env M n):
    M.func (packedStep p) (extend s (extend c x))=packStepM M p s c x:=by
  unfold packedStep packStepM
  rw [model_compose M h,value_addM,value_mulM,value_shM,value_oneM]
  change addM M s (mulM M (M.func p _) (powM M c))=_
  congr 2
  congr 1
  funext j;cases j using Fin.cases
  · exact value_lenM M _ _
  · rfl

theorem pack_zeroM (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(x:Env M n):
    packM M p (zeroM M) x=zeroM M:=by
  unfold packM packedCode
  rw [notation_zeroM M h]
  · rw [model_compose M h,value_zM]
  · rw [model_compose M h,model_compose M h,value_zM,value_shM,value_oneM]
    exact zero_leM M h _

theorem packStep_clearM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(s c:M.Carrier)(x:Env M n)
    (hs:mspM M s (lenM M c)=zeroM M)
    (hp:M.func p (extend (lenM M c) x)=zeroM M∨M.func p (extend (lenM M c) x)=oneM M):
    mspM M (packStepM M p s c x) (succM M (lenM M c))=zeroM M:=by
  unfold packStepM
  rcases hp with hp|hp
  · rw [hp,zero_mulM M h hi,add_zeroM M h,msp_nextM M h hi hb,hs,half_zeroM M h hi hb]
  · rw [hp,ATG.GeoCutPVModelRing1102.one_mulM M h hi,msp_nextM M h hi hb,insert_pow_endM M h hi hb _ _ hs,half_oneM M h hi hb]

theorem pack_step_of_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(c:M.Carrier)(x:Env M n)(hc:c≠zeroM M)
    (hs:mspM M (packM M p (mspM M c (oneM M)) x) (lenM M (mspM M c (oneM M)))=zeroM M)
    (hp:M.func p (extend (lenM M (mspM M c (oneM M))) x)=zeroM M∨M.func p (extend (lenM M (mspM M c (oneM M))) x)=oneM M):
    packM M p c x=packStepM M p (packM M p (mspM M c (oneM M)) x) (mspM M c (oneM M)) x:=by
  let y:=mspM M c (oneM M)
  have hs':mspM M (packStepM M p (packM M p y x) y x) (lenM M c)=zeroM M:=by
    rw [len_stepM M h c hc];exact packStep_clearM M h hi hb p _ y x hs hp
  have hcap: M.le (packStepM M p (packM M p y x) y x) (powM M c):=(shift_end_lt_powM M h hi hb _ _ hs').1
  have hstep:M.func (packedStep p) (extend (packM M p y x) (extend y x))=packStepM M p (packM M p y x) y x:=packedStep_modelM M h p _ _ _
  rcases binary_cases M h c with he|ho
  · have hy:y≠zeroM M:=by intro hz;apply hc;change c=mulM M (twoM M) y at he;rw [hz,mul_zeroM M h] at he;exact he
    have hg:=notation_evenM M h (.compose z) (packedStep p) (packedStep p) (.compose (sh (.var 0) one)) x y hy
    change (M.le (M.func (packedStep p) (extend (packM M p y x) (extend y x))) (M.func (.compose (sh (.var 0) one)) (extend (mulM M (twoM M) y) x))) →
      packM M p (mulM M (twoM M) y) x=M.func (packedStep p) (extend (packM M p y x) (extend y x)) at hg
    rw [hstep,model_compose M h,value_shM,value_oneM] at hg
    change c=mulM M (twoM M) y at he
    calc
      _=packM M p (mulM M (twoM M) y) x:=congrArg (fun u=>packM M p u x) he
      _=_:=hg (by change M.le _ (powM M (mulM M (twoM M) y));rw [←he];exact hcap)
  · have hg:=notation_oddM M h (.compose z) (packedStep p) (packedStep p) (.compose (sh (.var 0) one)) x y
    change (M.le (M.func (packedStep p) (extend (packM M p y x) (extend y x))) (M.func (.compose (sh (.var 0) one)) (extend (succM M (mulM M (twoM M) y)) x))) →
      packM M p (succM M (mulM M (twoM M) y)) x=M.func (packedStep p) (extend (packM M p y x) (extend y x)) at hg
    rw [hstep,model_compose M h,value_shM,value_oneM] at hg
    change c=succM M (mulM M (twoM M) y) at ho
    calc
      _=packM M p (succM M (mulM M (twoM M) y)) x:=congrArg (fun u=>packM M p u x) ho
      _=_:=hg (by change M.le _ (powM M (succM M (mulM M (twoM M) y)));rw [←ho];exact hcap)

theorem pack_clearM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(x:Env M n)
    (hp:∀ j,M.func p (extend j x)=zeroM M∨M.func p (extend j x)=oneM M):∀ c,
    mspM M (packM M p c x) (lenM M c)=zeroM M:=by
  let f:OpenFormula (n+1):=.eq (ms (.app (packedCode p) Term.var) (len (.var 0))) z
  apply pind_model M h f x (fun c=>mspM M (packM M p c x) (lenM M c)=zeroM M)
  · intro c;change (value M (ms (.app (packedCode p) Term.var) (len (.var 0))) (extend c x)=value M z (extend c x))↔_
    rw [value_mspM,value_lenM,value_zM];rfl
  · rw [pack_zeroM M h,len_zeroM M h,msp_zeroM M h]
  · intro c ih
    by_cases hc:c=zeroM M
    · subst c;rw [pack_zeroM M h,len_zeroM M h,msp_zeroM M h]
    · rw [pack_step_of_boundM M h hi hb p c x hc ih (hp _),len_stepM M h c hc]
      exact packStep_clearM M h hi hb p _ _ x ih (hp _)

theorem pack_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(x:Env M n)
    (hp:∀ j,M.func p (extend j x)=zeroM M∨M.func p (extend j x)=oneM M)(c:M.Carrier)(hc:c≠zeroM M):
    packM M p c x=packStepM M p (packM M p (mspM M c (oneM M)) x) (mspM M c (oneM M)) x:=
  pack_step_of_boundM M h hi hb p c x hc (pack_clearM M h hi hb p x hp _) (hp _)

theorem pack_lengthM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(x:Env M n)
    (hp:∀ j,M.func p (extend j x)=zeroM M∨M.func p (extend j x)=oneM M)(c:M.Carrier):
    M.le (lenM M (packM M p c x)) (lenM M c):=
  shift_zero_implies_lengthM M h hi hb _ _ (pack_clearM M h hi hb p x hp c)

#print axioms pack_clearM
#print axioms pack_stepM
#print axioms pack_lengthM
end
end ATG.GeoCutPVModelPacked1103
