import AtomicFormula2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2549 ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Quantifier-free formula syntax guard, exactly beta-serialized proof
-- of well-formedness. Equality atom references separate actual term guards;
-- negation and implication reference earlier valid formula-code indices.
def propAtomAt (c:PATerm):DFormula:=.ex (.ex (dand
  (termGuardAt (.var 1)) (dand (termGuardAt (.var 0))
    (.eq (liftT (liftT c)) (eqCodeT (.var 1) (.var 0))))))
def propAtomAtSigma (c:PATerm):Sigma (propAtomAt c):=sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (termGuardAtSigma _) (sigma_of_bounded (.eq _ _)))))
def propUnaryD:DFormula:=.ex (.ex (dand (dlt (.var 1) (.var 2))
  (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (.eq (.var 5) (negT (.var 0))))))
def propUnarySigma:Sigma propUnaryD:=sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
  (sigma_and (sigma_beta _ _ _ _) (sigma_of_bounded (.eq _ _)))))
def propLocalD:DFormula:=dor (propAtomAt (.var 3)) (dor propUnaryD (termBinaryD impT))
def propLocalSigma:Sigma propLocalD:=sigma_or (propAtomAtSigma _) (sigma_or propUnarySigma (termBinarySigma _))
def propLocalAt (k a b c:PATerm):DFormula:=substF (eqArgs4 k a b c) propLocalD
def propLocalAtSigma (k a b c:PATerm):Sigma (propLocalAt k a b c):=sigma_subst _ propLocalSigma
def propTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (propLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
def propTraceSigma:Sigma propTraceD:=sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (propLocalAtSigma _ _ _ _)))
def propTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) propTraceD
def propTraceAtSigma (n a b:PATerm):Sigma (propTraceAt n a b):=sigma_subst _ propTraceSigma
def propGuardD:DFormula:=.ex (.ex (.ex (dand (propTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
def propGuardSigma:Sigma propGuardD:=sigma_ex (sigma_ex (sigma_ex (sigma_and (propTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))
def propGuardAt (c:PATerm):DFormula:=substF (oneMap c) propGuardD
def propGuardAtSigma (c:PATerm):Sigma (propGuardAt c):=sigma_subst _ propGuardSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def PropAtom (c:A.α):Prop:=∃u v,TermGuard A P u∧TermGuard A P v∧c=eqCodeM A u v
def PropUnary (k a b c:A.α):Prop:=∃i,ltP A i k∧c=negM A (betaM A P a b i)
def PropLocal (k a b c:A.α):Prop:=PropAtom A P c∨PropUnary A P k a b c∨TermBinary A P (impM A) k a b c
def PropTrace (n a b:A.α):Prop:=∀k,leP A k n→PropLocal A P k a b (betaM A P a b k)
def PropGuard (c:A.α):Prop:=∃n a b,PropTrace A P n a b∧betaM A P a b n=c

theorem atomAt_model (ρ:A.Env)(c:PATerm):feval A ρ (propAtomAt c)↔PropAtom A P (teval A ρ c):=by
  change (∃u v,feval A (push v (push u ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P]
  change (∃u v,TermGuard A P u∧TermGuard A P v∧
    teval A (push v (push u ρ)) (liftT (liftT c))=eqCodeM A u v)↔_
  simp only [Arithmetic.liftT_eval,PropAtom]

theorem propUnary_model (ρ:A.Env):feval A ρ propUnaryD↔PropUnary A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃i u,feval A (push u (push i ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,betaAt_model A P]
  change (∃i u,ltP A i (ρ 0)∧u=betaM A P (ρ 1) (ρ 2) i∧ρ 3=negM A u)↔_
  constructor
  · rintro ⟨i,u,hi,rfl,h⟩;exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩;exact ⟨i,_,hi,rfl,h⟩

theorem propLocal_model (ρ:A.Env):feval A ρ propLocalD↔PropLocal A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  unfold propLocalD PropLocal
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,atomAt_model A P,propUnary_model A P,
    binary_model A P impT (impM A) (fun _ _ _=>rfl)]
  rfl

theorem propLocalAt_model (ρ:A.Env)(k a b c:PATerm):feval A ρ (propLocalAt k a b c)↔
    PropLocal A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ c):=by
  rw [propLocalAt,Arithmetic.substF_eval,propLocal_model A P]
  rfl

theorem propTrace_model (ρ:A.Env):feval A ρ propTraceD↔PropTrace A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [propTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,propLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧PropLocal A P k (ρ 1) (ρ 2) y)↔_
  simp only [PropTrace,lt_succ_le A C,exists_eq_left]

theorem propTraceAt_model (ρ:A.Env)(n a b:PATerm):feval A ρ (propTraceAt n a b)↔
    PropTrace A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [propTraceAt,Arithmetic.substF_eval,propTrace_model A P]
  rfl

theorem propGuard_model (ρ:A.Env):feval A ρ propGuardD↔PropGuard A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,propTraceAt_model A P]
  change (∃n a b,PropTrace A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [PropGuard,eq_comm]

theorem propGuardAt_model (ρ:A.Env)(c:PATerm):feval A ρ (propGuardAt c)↔
    PropGuard A P (teval A ρ c):=by
  rw [propGuardAt,Arithmetic.substF_eval,propGuard_model A P]
  rfl

#print axioms propGuardSigma
#print axioms atomAt_model
#print axioms propLocal_model
#print axioms propTrace_model
#print axioms propGuardAt_model
end ATG.PAResearch.L2733
