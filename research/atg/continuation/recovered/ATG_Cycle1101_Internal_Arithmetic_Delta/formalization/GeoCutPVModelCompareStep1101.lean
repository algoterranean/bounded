import GeoCutPVModelLength1101

/-! Actual formed comparator's single-step semantics in arbitrary models.
The comparison bit is proved correct on each stage; the whole stated
clocked comparison additionally needs its internal clock-length lemma. -/
namespace ATG.GeoCutPVModelCompareStep1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVNamedPower ATG.BinaryPVGrammarBits
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelBool1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem zero_mulM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):∀ a,mulM M (zeroM M) a=zeroM M:=by
  let p:OpenFormula 1:=.eq (mul z (.var 0)) z
  apply open_induction M hi p Fin.elim0 (fun a=>mulM M (zeroM M) a=zeroM M)
  · intro a;change (value M (mul z (.var 0)) (extend a Fin.elim0)=value M z (extend a Fin.elim0))↔_
    rw [value_mulM,value_zM];rfl
  · exact mul_zeroM M h _
  · intro a ih;rw [mul_succM M h,ih,add_zeroM M h]

theorem mul_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):mulM M a (oneM M)=a:=by
  unfold oneM;rw [mul_succM M h,mul_zeroM M h,zero_addM M h hi]

theorem eqBitT_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M){n:Nat}(a b:Term n)(x:Env M n)
    (ha:value M a x=zeroM M∨value M a x=oneM M)(hb:value M b x=zeroM M∨value M b x=oneM M):
    value M (eqBitT a b) x=if value M a x=value M b x then oneM M else zeroM M:=by
  unfold eqBitT
  rw [value_addM,value_mulM,value_mulM,notTerm_model,notTerm_model,not_exactM M h hi,not_exactM M h hi]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    simp [ha,hb,one_ne_zero M h,Ne.symm (one_ne_zero M h),mul_oneM M h hi,mul_zeroM M h,zero_mulM M h hi,zero_addM M h hi,add_zeroM M h]

def bitM (M:Structure)(a j:M.Carrier):M.Carrier:=M.func bitCode ![a,j]
def compStepM (M:Structure)(s j a b:M.Carrier):M.Carrier:=M.func leStep ![s,j,a,b]

theorem bitTermM (M:Structure){n:Nat}(a j:Term n)(x:Env M n):value M (bitT a j) x=bitM M (value M a x) (value M j x):=by
  change M.func bitCode _=_;congr 1;funext k;fin_cases k <;>rfl

theorem leStep_exactM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(s j a b:M.Carrier):
    compStepM M s j a b=if bitM M a j=bitM M b j then s else notM M (bitM M a j):=by
  unfold compStepM leStep
  rw [model_compose M h,chooseT_exactM M h hi,notTerm_model]
  have ha:value M ac ![s,j,a,b]=bitM M a j:=bitTermM _ _ _ _
  have hb:value M bc ![s,j,a,b]=bitM M b j:=bitTermM _ _ _ _
  rw [eqBitT_model M h hi ac bc ![s,j,a,b] (by rw [ha]; exact bit_booleanM M h hi _ _) (by rw [hb];exact bit_booleanM M h hi _ _),ha,hb]
  by_cases he:bitM M a j=bitM M b j <;> simp [he,one_ne_zero M h] <;> rfl

theorem leStep_booleanM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(s j a b:M.Carrier)
    (hs:s=zeroM M∨s=oneM M):compStepM M s j a b=zeroM M∨compStepM M s j a b=oneM M:=by
  rw [leStep_exactM M h hi]
  split
  · exact hs
  · rw [not_exactM M h hi];split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- The single-loop step returns one iff the most recently seen differing
bit chooses the smaller operand, or the unchanged old flag was one. -/
theorem step_one_iff (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(s j a b:M.Carrier):
    compStepM M s j a b=oneM M↔
      (bitM M a j=bitM M b j∧s=oneM M)∨(bitM M a j=zeroM M∧bitM M b j=oneM M):=by
  rw [leStep_exactM M h hi,not_exactM M h hi]
  rcases bit_booleanM M h hi a j with ha|ha <;> rcases bit_booleanM M h hi b j with hb|hb <;>
    simp [bitM,ha,hb,one_ne_zero M h,Ne.symm (one_ne_zero M h)] at *

#print axioms leStep_exactM
#print axioms leStep_booleanM
#print axioms step_one_iff
end
end ATG.GeoCutPVModelCompareStep1101
