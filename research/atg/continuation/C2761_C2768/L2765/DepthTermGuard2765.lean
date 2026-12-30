import WitnessLiteral2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2549 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2717
open ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2589
open ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- General de Bruijn variable substitution at internal depth d. Code 5*i.
def varCodeT (i:PATerm):PATerm:=.mul (PATerm.numeral 5) i
def varCodeM (A:Arithmetic)(i:A.α):A.α:=A.mul (numM A 5) i
-- Env [v,u,k,a,b,w,d]. Bound variables untouched; selected variable d
-- replaced by closed w; strictly higher free indices lower by one.
def depthVarD:DFormula:=dor
  (dand (.eq (.var 1) (varCodeT (.var 6))) (.eq (.var 0) (.var 5)))
  (dor (.ex (dand (dlt (.var 0) (.var 7))
    (dand (.eq (.var 2) (varCodeT (.var 0))) (.eq (.var 1) (.var 2)))))
    (.ex (dand (dle (.var 7) (.var 0))
      (dand (.eq (.var 2) (varCodeT (.succ (.var 0)))) (.eq (.var 1) (varCodeT (.var 0)))))))
def depthVarSigma:Sigma depthVarD:=sigma_or
  (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _)))
  (sigma_or (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _)))))
    (sigma_ex (sigma_and (sigma_of_bounded (.le _ _))
      (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _))))))
def depthTermLocalD:DFormula:=dor depthVarD (dor subConstD
  (dor (subUnaryD succCodeT) (dor (subBinaryD addCodeT) (subBinaryD mulCodeT))))
def depthTermLocalSigma:Sigma depthTermLocalD:=sigma_or depthVarSigma
  (sigma_or (sigma_and (sigma_of_bounded (.eq _ _)) (termGuardAtSigma _))
    (sigma_or (subUnarySigma _) (sigma_or (subBinarySigma _) (subBinarySigma _))))
def depthArgs7 (v u k a b w d:PATerm):TS
  | 0=>v | 1=>u | 2=>k | 3=>a | 4=>b | 5=>w | 6=>d | _=>.zero
def depthTermLocalAt (v u k a b w d:PATerm):DFormula:=substF (depthArgs7 v u k a b w d) depthTermLocalD
def depthTermLocalAtSigma (v u k a b w d:PATerm):Sigma (depthTermLocalAt v u k a b w d):=sigma_subst _ depthTermLocalSigma
-- Env [n,a,b,w,d].
def depthTermTraceD:DFormula:=dallBelow (.succ (.var 0)) (.ex (.ex
  (dand (subReadAt (.var 4) (.var 5) (.var 2) (.var 1) (.var 0))
    (depthTermLocalAt (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6) (.var 7)))))
def depthTermTraceSigma:Sigma depthTermTraceD:=sigma_dall _
  (sigma_ex (sigma_ex (sigma_and (subReadSigma _ _ _ _ _) (depthTermLocalAtSigma _ _ _ _ _ _ _))))
def depthArgs5 (n a b w d:PATerm):TS
  | 0=>n | 1=>a | 2=>b | 3=>w | 4=>d | _=>.zero
def depthTermTraceAt (n a b w d:PATerm):DFormula:=substF (depthArgs5 n a b w d) depthTermTraceD
def depthTermTraceAtSigma (n a b w d:PATerm):Sigma (depthTermTraceAt n a b w d):=sigma_subst _ depthTermTraceSigma
-- Env [d,w,u,v] then bind n,a,b.
def depthTermD:DFormula:=.ex (.ex (.ex (dand (depthTermTraceAt (.var 2) (.var 1) (.var 0) (.var 4) (.var 3))
    (subReadAt (.var 1) (.var 0) (.var 2) (.var 5) (.var 6)))))
def depthTermSigma:Sigma depthTermD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (depthTermTraceAtSigma _ _ _ _ _) (subReadSigma _ _ _ _ _))))
def depthTermAt (d w u v:PATerm):DFormula:=substF (eqArgs4 d w u v) depthTermD
def depthTermAtSigma (d w u v:PATerm):Sigma (depthTermAt d w u v):=sigma_subst _ depthTermSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def DepthVar (v u w d:A.α):Prop:=
  (u=varCodeM A d∧v=w)∨(∃i,ltP A i d∧u=varCodeM A i∧v=u)∨
    (∃i,leP A d i∧u=varCodeM A (A.succ i)∧v=varCodeM A i)
def DepthTermLocal (v u k a b w d:A.α):Prop:=
  DepthVar A v u w d∨(u=v∧TermGuard A P u)∨SubUnary A P (succCodeM A) v u k a b∨
  SubBinary A P (addCodeM A) v u k a b∨SubBinary A P (mulCodeM A) v u k a b
def DepthTermTrace (n a b w d:A.α):Prop:=∀k,leP A k n→
  ∃u v,PairRead A P a b k u v∧DepthTermLocal A P v u k a b w d
def DepthTermGuard (d w u v:A.α):Prop:=∃n a b,DepthTermTrace A P n a b w d∧PairRead A P a b n u v

theorem depthVar_model (ρ:A.Env):feval A ρ depthVarD↔DepthVar A (ρ 0) (ρ 1) (ρ 5) (ρ 6):=by
  unfold depthVarD DepthVar
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dand_eval]
  change (ρ 1=varCodeM A (ρ 6)∧ρ 0=ρ 5)∨
    (∃i,feval A (push i ρ) (dand _ _))∨(∃i,feval A (push i ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,dle_eval_pure]
  rfl

theorem depthTermLocal_model (ρ:A.Env):feval A ρ depthTermLocalD↔DepthTermLocal A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6):=by
  unfold depthTermLocalD DepthTermLocal
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,
    depthVar_model A,subUnary_model A P succCodeT (succCodeM A) (fun _ _=>rfl),
    subBinary_model A P addCodeT (addCodeM A) (fun _ _ _=>rfl),
    subBinary_model A P mulCodeT (mulCodeM A) (fun _ _ _=>rfl)]
  unfold subConstD
  rw [Arithmetic.dand_eval,guardAt_model A P]
  rfl

theorem depthTermLocalAt_model (ρ:A.Env)(v u k a b w d:PATerm):
    feval A ρ (depthTermLocalAt v u k a b w d)↔
      DepthTermLocal A P (teval A ρ v) (teval A ρ u) (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ w) (teval A ρ d):=by
  rw [depthTermLocalAt,Arithmetic.substF_eval,depthTermLocal_model A P]
  rfl

theorem depthTermTrace_model (ρ:A.Env):feval A ρ depthTermTraceD↔DepthTermTrace A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4):=by
  rw [depthTermTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃u v,feval A (push v (push u (push k ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subRead_model A P,depthTermLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃u v,PairRead A P (ρ 1) (ρ 2) k u v∧DepthTermLocal A P v u k (ρ 1) (ρ 2) (ρ 3) (ρ 4))↔_
  simp only [DepthTermTrace,lt_succ_le A C]

theorem depthTermTraceAt_model (ρ:A.Env)(n a b w d:PATerm):
    feval A ρ (depthTermTraceAt n a b w d)↔DepthTermTrace A P (teval A ρ n) (teval A ρ a) (teval A ρ b) (teval A ρ w) (teval A ρ d):=by
  rw [depthTermTraceAt,Arithmetic.substF_eval,depthTermTrace_model A P]
  rfl

theorem depthTerm_model (ρ:A.Env):feval A ρ depthTermD↔DepthTermGuard A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,depthTermTraceAt_model A P,subRead_model A P]
  rfl

theorem depthTermAt_model (ρ:A.Env)(d w u v:PATerm):
    feval A ρ (depthTermAt d w u v)↔DepthTermGuard A P (teval A ρ d) (teval A ρ w) (teval A ρ u) (teval A ρ v):=by
  rw [depthTermAt,Arithmetic.substF_eval,depthTerm_model A P]
  rfl

#print axioms depthVar_model
#print axioms depthTermLocal_model
#print axioms depthTermTrace_model
#print axioms depthTermSigma
#print axioms depthTermAt_model
end ATG.PAResearch.L2765
