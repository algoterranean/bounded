import FullEq2725
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2549 ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Actual finite tree of closed arithmetic term codes, serialized by
-- beta, with children strictly before parents. Env [k,a,b,c].
def termUnaryD:DFormula:=.ex (.ex (dand (dlt (.var 1) (.var 2))
  (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (.eq (.var 5) (succCodeT (.var 0))))))
def termBinaryD (op:PATerm→PATerm→PATerm):DFormula:=
  .ex (.ex (.ex (.ex (dand (dlt (.var 3) (.var 4))
    (dand (dlt (.var 2) (.var 4))
      (dand (dbeta (.var 5) (.var 6) (.var 3) (.var 1))
        (dand (dbeta (.var 5) (.var 6) (.var 2) (.var 0))
          (.eq (.var 7) (op (.var 1) (.var 0))))))))))
def termLocalD:DFormula:=dor (.eq (.var 3) zeroCodeT)
  (dor termUnaryD (dor (termBinaryD addCodeT) (termBinaryD mulCodeT)))
def termUnarySigma:Sigma termUnaryD:=sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
  (sigma_and (sigma_beta _ _ _ _) (sigma_of_bounded (.eq _ _)))))
def termBinarySigma (op:PATerm→PATerm→PATerm):Sigma (termBinaryD op):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (sigma_of_bounded (.lt _ _)) (sigma_and (sigma_beta _ _ _ _)
      (sigma_and (sigma_beta _ _ _ _) (sigma_of_bounded (.eq _ _)))))))))
def termLocalSigma:Sigma termLocalD:=sigma_or (sigma_of_bounded (.eq _ _))
  (sigma_or termUnarySigma (sigma_or (termBinarySigma _) (termBinarySigma _)))
def termLocalAt (k a b c:PATerm):DFormula:=substF (newArgs4 k a b c) termLocalD
def termLocalAtSigma (k a b c:PATerm):Sigma (termLocalAt k a b c):=sigma_subst _ termLocalSigma
def termTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (termLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
def termTraceSigma:Sigma termTraceD:=sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (termLocalAtSigma _ _ _ _)))
def termTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) termTraceD
def termTraceAtSigma (n a b:PATerm):Sigma (termTraceAt n a b):=sigma_subst _ termTraceSigma
def termGuardD:DFormula:=.ex (.ex (.ex (dand (termTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
def termGuardSigma:Sigma termGuardD:=sigma_ex (sigma_ex (sigma_ex (sigma_and (termTraceAtSigma _ _ _ ) (sigma_beta _ _ _ _))))
def termGuardAt (c:PATerm):DFormula:=substF (oneMap c) termGuardD
def termGuardAtSigma (c:PATerm):Sigma (termGuardAt c):=sigma_subst _ termGuardSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def TermUnary (k a b c:A.α):Prop:=∃i,ltP A i k∧c=succCodeM A (betaM A P a b i)
def TermBinary (op:A.α→A.α→A.α)(k a b c:A.α):Prop:=
  ∃i j,ltP A i k∧ltP A j k∧c=op (betaM A P a b i) (betaM A P a b j)
def TermLocal (k a b c:A.α):Prop:=c=zeroCodeM A∨TermUnary A P k a b c∨
  TermBinary A P (addCodeM A) k a b c∨TermBinary A P (mulCodeM A) k a b c
def TermTrace (n a b:A.α):Prop:=∀k,leP A k n→TermLocal A P k a b (betaM A P a b k)
def TermGuard (c:A.α):Prop:=∃n a b,TermTrace A P n a b∧betaM A P a b n=c

theorem unary_model (ρ:A.Env):feval A ρ termUnaryD↔TermUnary A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃i u,feval A (push u (push i ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,betaAt_model A P]
  change (∃i u,ltP A i (ρ 0)∧u=betaM A P (ρ 1) (ρ 2) i∧ρ 3=succCodeM A u)↔_
  constructor
  · rintro ⟨i,u,hi,rfl,h⟩;exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩;exact ⟨i,_,hi,rfl,h⟩

theorem binary_model (opT:PATerm→PATerm→PATerm)(opM:A.α→A.α→A.α)
    (he:∀ρ:A.Env,∀s t:PATerm,teval A ρ (opT s t)=opM (teval A ρ s) (teval A ρ t))
    (ρ:A.Env):feval A ρ (termBinaryD opT)↔TermBinary A P opM (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃i j u v,feval A (push v (push u (push j (push i ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,betaAt_model A P]
  change (∃i j u v,ltP A i (ρ 0)∧ltP A j (ρ 0)∧u=betaM A P (ρ 1) (ρ 2) i∧v=betaM A P (ρ 1) (ρ 2) j∧
    ρ 3=teval A (push v (push u (push j (push i ρ)))) (opT (.var 1) (.var 0)))↔_
  simp only [he]
  change (∃i j u v,ltP A i (ρ 0)∧ltP A j (ρ 0)∧u=betaM A P (ρ 1) (ρ 2) i∧v=betaM A P (ρ 1) (ρ 2) j∧ρ 3=opM u v)↔_
  constructor
  · rintro ⟨i,j,u,v,hi,hj,rfl,rfl,h⟩;exact ⟨i,j,hi,hj,h⟩
  · rintro ⟨i,j,hi,hj,h⟩;exact ⟨i,j,_,_,hi,hj,rfl,rfl,h⟩

theorem local_model (ρ:A.Env):feval A ρ termLocalD↔TermLocal A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  unfold termLocalD TermLocal
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,unary_model A P,
    binary_model A P addCodeT (addCodeM A) (fun _ _ _=>rfl),
    binary_model A P mulCodeT (mulCodeM A) (fun _ _ _=>rfl)]
  rfl

theorem localAt_model (ρ:A.Env)(k a b c:PATerm):feval A ρ (termLocalAt k a b c)↔
    TermLocal A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ c):=by
  rw [termLocalAt,Arithmetic.substF_eval,local_model A P]
  rfl

theorem trace_model (ρ:A.Env):feval A ρ termTraceD↔TermTrace A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [termTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,localAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧TermLocal A P k (ρ 1) (ρ 2) y)↔_
  simp only [TermTrace,lt_succ_le A C,exists_eq_left]

theorem traceAt_model (ρ:A.Env)(n a b:PATerm):feval A ρ (termTraceAt n a b)↔
    TermTrace A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [termTraceAt,Arithmetic.substF_eval,trace_model A P]
  rfl

theorem guard_model (ρ:A.Env):feval A ρ termGuardD↔TermGuard A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,traceAt_model A P]
  change (∃n a b,TermTrace A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [TermGuard,eq_comm]

theorem guardAt_model (ρ:A.Env)(c:PATerm):feval A ρ (termGuardAt c)↔
    TermGuard A P (teval A ρ c):=by
  rw [termGuardAt,Arithmetic.substF_eval,guard_model A P]
  rfl

#print axioms termGuardSigma
#print axioms local_model
#print axioms trace_model
#print axioms guardAt_model
end ATG.PAResearch.L2733
