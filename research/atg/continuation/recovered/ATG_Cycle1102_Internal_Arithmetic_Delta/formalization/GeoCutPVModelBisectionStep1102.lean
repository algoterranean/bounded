import GeoCutPVModelPowerShift1102
import BinaryPVBisectionWitness1071

/-! The actual binary-PV bisection procedure's model step and endpoint
bracket preservation, with the cap proved from primitive arithmetic. -/
namespace ATG.GeoCutPVModelBisectionStep1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVIteration
open ATG.BinaryPVBisectionWitness1071
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelDouble1101
open ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelPowerShift1102
open ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelClockArith1102
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def minM (M:Structure)(a b:M.Carrier):M.Carrier:=if M.le a b then a else b

theorem min_leftM (M:Structure){a b:M.Carrier}(h:M.le a b):minM M a b=a:=if_pos h

theorem min_rightM (M:Structure){a b:M.Carrier}(h:¬M.le a b):minM M a b=b:=if_neg h

def midM (M:Structure)(z j y:M.Carrier):M.Carrier:=addM M z (deltaM M y (succM M j))
def clippedM (M:Structure)(z j y:M.Carrier):M.Carrier:=minM M (midM M z j y) y

theorem mid_model (M:Structure){n:Nat}(z j y:M.Carrier)(x:Env M n):
    value M (mid (n:=n)) (extend z (extend j (extend y x)))=midM M z j y:=by
  unfold mid delta midM deltaM powM
  simp only [value_addM,value_mspM,value_shM,value_oneM,value_succM];rfl

theorem capped_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(z j y:M.Carrier)(x:Env M n):value M (capped (n:=n)) (extend z (extend j (extend y x)))=clippedM M z j y:=by
  unfold capped clippedM
  rw [chooseT_exactM M h hi,leT_correctM M h hi hb,mid_model]
  change (if (if M.le (midM M z j y) y then oneM M else zeroM M)=zeroM M then y else midM M z j y)=minM M (midM M z j y) y
  by_cases hc:M.le (midM M z j y) y <;> simp [hc,minM,one_ne_zero M h]

theorem query_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(z j y:M.Carrier)(x:Env M n):
    value M (query p) (extend z (extend j (extend y x)))=M.func p (extend (clippedM M z j y) x):=by
  change M.func p _=_;congr 1;funext i;cases i using Fin.cases with
  | zero=>exact capped_model M h hi hb _ _ _ _
  | succ i=>rfl

def bisStepM (M:Structure){n:Nat}(p:Code (n+1))(z j y:M.Carrier)(x:Env M n):M.Carrier:=
  M.func (step p) (extend z (extend j (extend y x)))

theorem bis_step_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(z j y:M.Carrier)(x:Env M n):
    bisStepM M p z j y x=if M.func p (extend (clippedM M z j y) x)=zeroM M then z else midM M z j y:=by
  unfold bisStepM step
  rw [model_compose M h,chooseT_exactM M h hi,query_model M h hi hb,mid_model];rfl

/-- Endpoint tests only: no monotonicity of p is used. -/
def Bracket (M:Structure){n:Nat}(p:Code (n+1))(z j y:M.Carrier)(x:Env M n):Prop:=
    M.le (addM M z (deltaM M y j)) (powM M y)∧
    M.func p (extend (minM M z y) x)≠zeroM M∧
    M.func p (extend (minM M (addM M z (deltaM M y j)) y) x)=zeroM M

theorem bis_bracket_zero (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(y:M.Carrier)(x:Env M n)
    (h0:M.func p (extend (zeroM M) x)≠zeroM M)(hy:M.func p (extend y x)=zeroM M):
    Bracket M p (zeroM M) (zeroM M) y x:=by
  unfold Bracket
  have hd:deltaM M y (zeroM M)=powM M y:=msp_zeroM M h _
  rw [hd,zero_addM M h hi,min_leftM M (zero_leM M h y),min_rightM M (lt_not_reverse M h hi hb (pow_dominatesM M h hi hb y))]
  exact ⟨le_reflM M h hi _,h0,hy⟩

/-- Exact standard-independent bisection bracket update and magnitude
bound on the next state, using actual model halves of the power. -/
theorem bis_bracket_step (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(z j y:M.Carrier)(x:Env M n)(hj:ltM M j (lenM M y))
    (hh:Bracket M p z j y x):Bracket M p (bisStepM M p z j y x) (succM M j) y x:=by
  have hd:=delta_stepM M h hi hb y j hj
  have he:addM M (midM M z j y) (deltaM M y (succM M j))=addM M z (deltaM M y j):=by
    unfold midM;rw [add_assocM M h hi,hd,double_addM M h hi]
  have hmid:M.le (midM M z j y) (addM M z (deltaM M y j)):=by
    rw [←he];exact add_ge_left M h hi _ _
  rw [bis_step_model M h hi hb]
  by_cases ht:M.func p (extend (clippedM M z j y) x)=zeroM M
  · rw [if_pos ht]
    refine ⟨le_transM M h hi hb _ _ hh.1 _ hmid,hh.2.1,?_⟩
    exact ht
  · rw [if_neg ht]
    refine ⟨?_,ht,?_⟩
    · rw [he];exact hh.1
    · rw [he];exact hh.2.2

theorem bis_step_cap (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(z j y:M.Carrier)(x:Env M n)(hj:ltM M j (lenM M y))
    (hh:Bracket M p z j y x):M.le (bisStepM M p z j y x) (powM M y):=by
  have he:=bis_bracket_step M h hi hb p z j y x hj hh
  exact le_transM M h hi hb _ _ he.1 _ (add_ge_left M h hi _ _)

#print axioms bis_step_model
#print axioms bis_bracket_step
#print axioms bis_step_cap
end
end ATG.GeoCutPVModelBisectionStep1102
