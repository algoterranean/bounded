import ClosedTerm2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2549 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2717
open ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Read one beta slot containing a Mathlib pairing of two historical
-- syntax codes (body, instance). Pair coding is only the trace carrier.
def subReadAt (a b i u v:PATerm):DFormula:=.ex (dand
  (dbeta (liftT a) (liftT b) (liftT i) (.var 0))
  (pairAt (liftT u) (liftT v) (.var 0)))
def subReadSigma (a b i u v:PATerm):Sigma (subReadAt a b i u v):=
  sigma_ex (sigma_and (sigma_beta _ _ _ _) (pairAt_sigma _ _ _))

-- Env [v,u,k,a,b,w], body u, instance v, replacement w.
def subVarD:DFormula:=dand (.eq (.var 1) .zero) (.eq (.var 0) (.var 5))
def subConstD:DFormula:=dand (.eq (.var 1) (.var 0)) (termGuardAt (.var 1))
def subUnaryD (op:PATerm→PATerm):DFormula:=.ex (.ex (.ex
  (dand (dlt (.var 2) (.var 5))
    (dand (subReadAt (.var 6) (.var 7) (.var 2) (.var 1) (.var 0))
      (dand (.eq (.var 4) (op (.var 1))) (.eq (.var 3) (op (.var 0))))))))
def subBinaryD (op:PATerm→PATerm→PATerm):DFormula:=.ex (.ex (.ex (.ex (.ex (.ex
  (dand (dlt (.var 5) (.var 8))
    (dand (dlt (.var 4) (.var 8))
      (dand (subReadAt (.var 9) (.var 10) (.var 5) (.var 3) (.var 2))
        (dand (subReadAt (.var 9) (.var 10) (.var 4) (.var 1) (.var 0))
          (dand (.eq (.var 7) (op (.var 3) (.var 1))) (.eq (.var 6) (op (.var 2) (.var 0)))))))))))))
def subUnarySigma (op:PATerm→PATerm):Sigma (subUnaryD op):=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (subReadSigma _ _ _ _ _) (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _)))))))
def subBinarySigma (op:PATerm→PATerm→PATerm):Sigma (subBinaryD op):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex
    (sigma_and (sigma_of_bounded (.lt _ _)) (sigma_and (sigma_of_bounded (.lt _ _))
      (sigma_and (subReadSigma _ _ _ _ _) (sigma_and (subReadSigma _ _ _ _ _)
        (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _))))))))))))
def subTermLocalD:DFormula:=dor subVarD (dor subConstD
  (dor (subUnaryD succCodeT) (dor (subBinaryD addCodeT) (subBinaryD mulCodeT))))
def subTermLocalSigma:Sigma subTermLocalD:=sigma_or
  (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _)))
  (sigma_or (sigma_and (sigma_of_bounded (.eq _ _)) (termGuardAtSigma _))
    (sigma_or (subUnarySigma _) (sigma_or (subBinarySigma _) (subBinarySigma _))))
def subArgs6 (v u k a b w:PATerm):TS
  | 0=>v | 1=>u | 2=>k | 3=>a | 4=>b | 5=>w | _=>.zero
def subTermLocalAt (v u k a b w:PATerm):DFormula:=substF (subArgs6 v u k a b w) subTermLocalD
def subTermLocalAtSigma (v u k a b w:PATerm):Sigma (subTermLocalAt v u k a b w):=sigma_subst _ subTermLocalSigma

-- Env [n,a,b,w]; each beta row has body and instance codes.
def subTermTraceD:DFormula:=dallBelow (.succ (.var 0)) (.ex (.ex
  (dand (subReadAt (.var 4) (.var 5) (.var 2) (.var 1) (.var 0))
    (subTermLocalAt (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6)))))
def subTermTraceSigma:Sigma subTermTraceD:=sigma_dall _
  (sigma_ex (sigma_ex (sigma_and (subReadSigma _ _ _ _ _) (subTermLocalAtSigma _ _ _ _ _ _))))
def subTermTraceAt (n a b w:PATerm):DFormula:=substF (eqArgs4 n a b w) subTermTraceD
def subTermTraceAtSigma (n a b w:PATerm):Sigma (subTermTraceAt n a b w):=sigma_subst _ subTermTraceSigma

-- Env [w,u,v]. Bind n,a,b; final row pair(u,v).
def subTermD:DFormula:=.ex (.ex (.ex (dand (subTermTraceAt (.var 2) (.var 1) (.var 0) (.var 3))
    (subReadAt (.var 1) (.var 0) (.var 2) (.var 4) (.var 5)))))
def subTermSigma:Sigma subTermD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (subTermTraceAtSigma _ _ _ _) (subReadSigma _ _ _ _ _))))
def subTermAt (w u v:PATerm):DFormula:=substF (args3 w u v) subTermD
def subTermAtSigma (w u v:PATerm):Sigma (subTermAt w u v):=sigma_subst _ subTermSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def PairRead (a b i u v:A.α):Prop:=betaM A P a b i=pairVal A u v
theorem subRead_model (ρ:A.Env)(a b i u v:PATerm):
    feval A ρ (subReadAt a b i u v)↔PairRead A P (teval A ρ a) (teval A ρ b) (teval A ρ i) (teval A ρ u) (teval A ρ v):=by
  change (∃d,feval A (push d ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,pairAt_model_value,Arithmetic.liftT_eval]
  change (∃d,d=betaM A P (teval A ρ a) (teval A ρ b) (teval A ρ i)∧d=pairVal A (teval A ρ u) (teval A ρ v))↔_
  simp only [exists_eq_left,PairRead]

def SubUnary (op:A.α→A.α)(v u k a b:A.α):Prop:=
  ∃i s t,ltP A i k∧PairRead A P a b i s t∧u=op s∧v=op t
def SubBinary (op:A.α→A.α→A.α)(v u k a b:A.α):Prop:=
  ∃i j s t r z,ltP A i k∧ltP A j k∧PairRead A P a b i s t∧PairRead A P a b j r z∧u=op s r∧v=op t z
def SubTermLocal (v u k a b w:A.α):Prop:=
  (u=A.zero∧v=w)∨(u=v∧TermGuard A P u)∨
  SubUnary A P (succCodeM A) v u k a b∨
  SubBinary A P (addCodeM A) v u k a b∨SubBinary A P (mulCodeM A) v u k a b
def SubTermTrace (n a b w:A.α):Prop:=∀k,leP A k n→
  ∃u v,PairRead A P a b k u v∧SubTermLocal A P v u k a b w
def SubTermGuard (w u v:A.α):Prop:=∃n a b,SubTermTrace A P n a b w∧PairRead A P a b n u v

theorem subUnary_model (opT:PATerm→PATerm)(opM:A.α→A.α)
    (he:∀ρ:A.Env,∀s:PATerm,teval A ρ (opT s)=opM (teval A ρ s))(ρ:A.Env):
    feval A ρ (subUnaryD opT)↔SubUnary A P opM (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4):=by
  change (∃i s t,feval A (push t (push s (push i ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,subRead_model A P]
  change (∃i s t,ltP A i (ρ 2)∧PairRead A P (ρ 3) (ρ 4) i s t∧
    ρ 1=teval A (push t (push s (push i ρ))) (opT (.var 1))∧
    ρ 0=teval A (push t (push s (push i ρ))) (opT (.var 0)))↔_
  simp only [he]
  rfl

theorem subBinary_model (opT:PATerm→PATerm→PATerm)(opM:A.α→A.α→A.α)
    (he:∀ρ:A.Env,∀s t:PATerm,teval A ρ (opT s t)=opM (teval A ρ s) (teval A ρ t))(ρ:A.Env):
    feval A ρ (subBinaryD opT)↔SubBinary A P opM (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4):=by
  change (∃i j s t r z,feval A (push z (push r (push t (push s (push j (push i ρ)))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,subRead_model A P]
  change (∃i j s t r z,ltP A i (ρ 2)∧ltP A j (ρ 2)∧PairRead A P (ρ 3) (ρ 4) i s t∧PairRead A P (ρ 3) (ρ 4) j r z∧
    ρ 1=teval A (push z (push r (push t (push s (push j (push i ρ)))))) (opT (.var 3) (.var 1))∧
    ρ 0=teval A (push z (push r (push t (push s (push j (push i ρ)))))) (opT (.var 2) (.var 0)))↔_
  simp only [he]
  rfl

theorem subTermLocal_model (ρ:A.Env):feval A ρ subTermLocalD↔SubTermLocal A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5):=by
  unfold subTermLocalD SubTermLocal
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,
    subUnary_model A P succCodeT (succCodeM A) (fun _ _=>rfl),
    subBinary_model A P addCodeT (addCodeM A) (fun _ _ _=>rfl),
    subBinary_model A P mulCodeT (mulCodeM A) (fun _ _ _=>rfl)]
  unfold subVarD subConstD
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,guardAt_model A P]
  rfl

theorem subTermLocalAt_model (ρ:A.Env)(v u k a b w:PATerm):
    feval A ρ (subTermLocalAt v u k a b w)↔
      SubTermLocal A P (teval A ρ v) (teval A ρ u) (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ w):=by
  rw [subTermLocalAt,Arithmetic.substF_eval,subTermLocal_model A P]
  rfl

theorem subTermTrace_model (ρ:A.Env):feval A ρ subTermTraceD↔SubTermTrace A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  rw [subTermTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃u v,feval A (push v (push u (push k ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subRead_model A P,subTermLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃u v,PairRead A P (ρ 1) (ρ 2) k u v∧SubTermLocal A P v u k (ρ 1) (ρ 2) (ρ 3))↔_
  simp only [SubTermTrace,lt_succ_le A C]

theorem subTermTraceAt_model (ρ:A.Env)(n a b w:PATerm):
    feval A ρ (subTermTraceAt n a b w)↔SubTermTrace A P (teval A ρ n) (teval A ρ a) (teval A ρ b) (teval A ρ w):=by
  rw [subTermTraceAt,Arithmetic.substF_eval,subTermTrace_model A P]
  rfl

theorem subTerm_model (ρ:A.Env):feval A ρ subTermD↔SubTermGuard A P (ρ 0) (ρ 1) (ρ 2):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subTermTraceAt_model A P,subRead_model A P]
  rfl

theorem subTermAt_model (ρ:A.Env)(w u v:PATerm):feval A ρ (subTermAt w u v)↔
    SubTermGuard A P (teval A ρ w) (teval A ρ u) (teval A ρ v):=by
  rw [subTermAt,Arithmetic.substF_eval,subTerm_model A P]
  rfl

#print axioms subRead_model
#print axioms subTermLocal_model
#print axioms subTermTrace_model
#print axioms subTermSigma
#print axioms subTermAt_model
end ATG.PAResearch.L2741
