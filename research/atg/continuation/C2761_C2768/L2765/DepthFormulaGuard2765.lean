import DepthTermClosure2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2549 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2717
open ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- A formula trace node pays its own depth as a third code field.
-- Pair(d,pair(body,instance)); depth increments for binder children.
def tripleReadAt (a b i d u v:PATerm):DFormula:=.ex (dand
  (subReadAt (liftT a) (liftT b) (liftT i) (liftT d) (.var 0))
  (pairAt (liftT u) (liftT v) (.var 0)))
def tripleReadSigma (a b i d u v:PATerm):Sigma (tripleReadAt a b i d u v):=
  sigma_ex (sigma_and (subReadSigma _ _ _ _ _) (pairAt_sigma _ _ _))

-- Env [v,u,k,a,b,w,d]. Atom term substitution at paid depth d.
def depthAtomD:DFormula:=.ex (.ex (.ex (.ex
  (dand (depthTermAt (.var 10) (.var 9) (.var 3) (.var 2))
    (dand (depthTermAt (.var 10) (.var 9) (.var 1) (.var 0))
      (dand (.eq (.var 5) (eqCodeT (.var 3) (.var 1)))
        (.eq (.var 4) (eqCodeT (.var 2) (.var 0)))))))))
def depthAtomSigma:Sigma depthAtomD:=sigma_ex (sigma_ex (sigma_ex (sigma_ex
  (sigma_and (depthTermAtSigma _ _ _ _) (sigma_and (depthTermAtSigma _ _ _ _)
    (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _))))))))
-- Unary step can be same depth (negation) or successor depth (all/ex).
def depthUnaryD (op:PATerm→PATerm)(next:PATerm→PATerm):DFormula:=.ex (.ex (.ex
  (dand (dlt (.var 2) (.var 5))
    (dand (tripleReadAt (.var 6) (.var 7) (.var 2) (next (.var 9)) (.var 1) (.var 0))
      (dand (.eq (.var 4) (op (.var 1))) (.eq (.var 3) (op (.var 0))))))))
def depthUnarySigma (op next:PATerm→PATerm):Sigma (depthUnaryD op next):=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (tripleReadSigma _ _ _ _ _ _) (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _)))))))
def depthBinaryD (op:PATerm→PATerm→PATerm):DFormula:=.ex (.ex (.ex (.ex (.ex (.ex
  (dand (dlt (.var 5) (.var 8))
    (dand (dlt (.var 4) (.var 8))
      (dand (tripleReadAt (.var 9) (.var 10) (.var 5) (.var 12) (.var 3) (.var 2))
        (dand (tripleReadAt (.var 9) (.var 10) (.var 4) (.var 12) (.var 1) (.var 0))
          (dand (.eq (.var 7) (op (.var 3) (.var 1))) (.eq (.var 6) (op (.var 2) (.var 0)))))))))))))
def depthBinarySigma (op:PATerm→PATerm→PATerm):Sigma (depthBinaryD op):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex
    (sigma_and (sigma_of_bounded (.lt _ _)) (sigma_and (sigma_of_bounded (.lt _ _))
      (sigma_and (tripleReadSigma _ _ _ _ _ _) (sigma_and (tripleReadSigma _ _ _ _ _ _)
        (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _))))))))))))
def depthFormLocalD:DFormula:=dor depthAtomD (dor (depthUnaryD negT id)
  (dor (depthBinaryD impT) (dor (depthUnaryD allT PATerm.succ) (depthUnaryD exCodeT PATerm.succ))))
def depthFormLocalSigma:Sigma depthFormLocalD:=sigma_or depthAtomSigma (sigma_or (depthUnarySigma _ _)
  (sigma_or (depthBinarySigma _) (sigma_or (depthUnarySigma _ _) (depthUnarySigma _ _))))
def depthFormLocalAt (v u k a b w d:PATerm):DFormula:=substF (depthArgs7 v u k a b w d) depthFormLocalD
def depthFormLocalAtSigma (v u k a b w d:PATerm):Sigma (depthFormLocalAt v u k a b w d):=sigma_subst _ depthFormLocalSigma
-- Env [n,a,b,w], bind k,d,u,v.
def depthFormTraceD:DFormula:=dallBelow (.succ (.var 0)) (.ex (.ex (.ex
  (dand (tripleReadAt (.var 5) (.var 6) (.var 3) (.var 2) (.var 1) (.var 0))
    (depthFormLocalAt (.var 0) (.var 1) (.var 3) (.var 5) (.var 6) (.var 7) (.var 2))))))
def depthFormTraceSigma:Sigma depthFormTraceD:=sigma_dall _
  (sigma_ex (sigma_ex (sigma_ex (sigma_and (tripleReadSigma _ _ _ _ _ _) (depthFormLocalAtSigma _ _ _ _ _ _ _)))))
def depthFormTraceAt (n a b w:PATerm):DFormula:=substF (eqArgs4 n a b w) depthFormTraceD
def depthFormTraceAtSigma (n a b w:PATerm):Sigma (depthFormTraceAt n a b w):=sigma_subst _ depthFormTraceSigma
def depthFormD:DFormula:=.ex (.ex (.ex (dand (depthFormTraceAt (.var 2) (.var 1) (.var 0) (.var 4))
    (tripleReadAt (.var 1) (.var 0) (.var 2) (.var 3) (.var 5) (.var 6)))))
def depthFormSigma:Sigma depthFormD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (depthFormTraceAtSigma _ _ _ _) (tripleReadSigma _ _ _ _ _ _))))
def depthFormAt (d w u v:PATerm):DFormula:=substF (eqArgs4 d w u v) depthFormD
def depthFormAtSigma (d w u v:PATerm):Sigma (depthFormAt d w u v):=sigma_subst _ depthFormSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def TripleRead (a b i d u v:A.α):Prop:=betaM A P a b i=pairVal A d (pairVal A u v)
theorem tripleRead_model (ρ:A.Env)(a b i d u v:PATerm):
    feval A ρ (tripleReadAt a b i d u v)↔TripleRead A P (teval A ρ a) (teval A ρ b) (teval A ρ i)
      (teval A ρ d) (teval A ρ u) (teval A ρ v):=by
  change (∃r,feval A (push r ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subRead_model A P,pairAt_model_value,Arithmetic.liftT_eval]
  change (∃r,PairRead A P (teval A ρ a) (teval A ρ b) (teval A ρ i) (teval A ρ d) r∧
    r=pairVal A (teval A ρ u) (teval A ρ v))↔_
  simp only [exists_eq_right,PairRead,TripleRead]

def DepthAtom (v u w d:A.α):Prop:=∃s t r z,DepthTermGuard A P d w s t∧DepthTermGuard A P d w r z∧
  u=eqCodeM A s r∧v=eqCodeM A t z
def DepthUnary (op next:A.α→A.α)(v u k a b d:A.α):Prop:=
  ∃i s t,ltP A i k∧TripleRead A P a b i (next d) s t∧u=op s∧v=op t
def DepthBinary (op:A.α→A.α→A.α)(v u k a b d:A.α):Prop:=
  ∃i j s t r z,ltP A i k∧ltP A j k∧TripleRead A P a b i d s t∧TripleRead A P a b j d r z∧u=op s r∧v=op t z
def DepthFormLocal (v u k a b w d:A.α):Prop:=DepthAtom A P v u w d∨
  DepthUnary A P (negM A) id v u k a b d∨DepthBinary A P (impM A) v u k a b d∨
  DepthUnary A P (allM A) A.succ v u k a b d∨DepthUnary A P (exCodeM A) A.succ v u k a b d
def DepthFormTrace (n a b w:A.α):Prop:=∀k,leP A k n→
  ∃d u v,TripleRead A P a b k d u v∧DepthFormLocal A P v u k a b w d
def DepthFormGuard (d w u v:A.α):Prop:=∃n a b,DepthFormTrace A P n a b w∧TripleRead A P a b n d u v

theorem depthAtom_model (ρ:A.Env):feval A ρ depthAtomD↔DepthAtom A P (ρ 0) (ρ 1) (ρ 5) (ρ 6):=by
  change (∃s t r z,feval A (push z (push r (push t (push s ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,depthTermAt_model A P]
  rfl

theorem depthUnary_model (opT nextT:PATerm→PATerm)(opM nextM:A.α→A.α)
    (he:∀ρ:A.Env,∀s:PATerm,teval A ρ (opT s)=opM (teval A ρ s))
    (hn:∀ρ:A.Env,∀s:PATerm,teval A ρ (nextT s)=nextM (teval A ρ s))(ρ:A.Env):
    feval A ρ (depthUnaryD opT nextT)↔DepthUnary A P opM nextM (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 6):=by
  change (∃i s t,feval A (push t (push s (push i ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,tripleRead_model A P]
  change (∃i s t,ltP A i (ρ 2)∧TripleRead A P (ρ 3) (ρ 4) i (teval A (push t (push s (push i ρ))) (nextT (.var 9))) s t∧
    ρ 1=teval A (push t (push s (push i ρ))) (opT (.var 1))∧
    ρ 0=teval A (push t (push s (push i ρ))) (opT (.var 0)))↔_
  simp only [he,hn]
  rfl

theorem depthBinary_model (opT:PATerm→PATerm→PATerm)(opM:A.α→A.α→A.α)
    (he:∀ρ:A.Env,∀s t:PATerm,teval A ρ (opT s t)=opM (teval A ρ s) (teval A ρ t))(ρ:A.Env):
    feval A ρ (depthBinaryD opT)↔DepthBinary A P opM (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 6):=by
  change (∃i j s t r z,feval A (push z (push r (push t (push s (push j (push i ρ)))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,tripleRead_model A P]
  change (∃i j s t r z,ltP A i (ρ 2)∧ltP A j (ρ 2)∧TripleRead A P (ρ 3) (ρ 4) i (ρ 6) s t∧TripleRead A P (ρ 3) (ρ 4) j (ρ 6) r z∧
    ρ 1=teval A (push z (push r (push t (push s (push j (push i ρ)))))) (opT (.var 3) (.var 1))∧
    ρ 0=teval A (push z (push r (push t (push s (push j (push i ρ)))))) (opT (.var 2) (.var 0)))↔_
  simp only [he]
  rfl

theorem depthFormLocal_model (ρ:A.Env):feval A ρ depthFormLocalD↔DepthFormLocal A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6):=by
  unfold depthFormLocalD DepthFormLocal
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dor_eval,
    depthAtom_model A P,depthUnary_model A P negT id (negM A) id (fun _ _=>rfl) (fun _ _=>rfl),
    depthBinary_model A P impT (impM A) (fun _ _ _=>rfl),
    depthUnary_model A P allT PATerm.succ (allM A) A.succ (fun _ _=>rfl) (fun _ _=>rfl),
    depthUnary_model A P exCodeT PATerm.succ (exCodeM A) A.succ (fun _ _=>rfl) (fun _ _=>rfl)]

theorem depthFormLocalAt_model (ρ:A.Env)(v u k a b w d:PATerm):
    feval A ρ (depthFormLocalAt v u k a b w d)↔
      DepthFormLocal A P (teval A ρ v) (teval A ρ u) (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ w) (teval A ρ d):=by
  rw [depthFormLocalAt,Arithmetic.substF_eval,depthFormLocal_model A P]
  rfl
theorem depthFormTrace_model (ρ:A.Env):feval A ρ depthFormTraceD↔DepthFormTrace A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  rw [depthFormTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃d u v,feval A (push v (push u (push d (push k ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,tripleRead_model A P,depthFormLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃d u v,TripleRead A P (ρ 1) (ρ 2) k d u v∧DepthFormLocal A P v u k (ρ 1) (ρ 2) (ρ 3) d)↔_
  simp only [DepthFormTrace,lt_succ_le A C]
theorem depthFormTraceAt_model (ρ:A.Env)(n a b w:PATerm):
    feval A ρ (depthFormTraceAt n a b w)↔DepthFormTrace A P (teval A ρ n) (teval A ρ a) (teval A ρ b) (teval A ρ w):=by
  rw [depthFormTraceAt,Arithmetic.substF_eval,depthFormTrace_model A P]
  rfl
theorem depthForm_model (ρ:A.Env):feval A ρ depthFormD↔DepthFormGuard A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,depthFormTraceAt_model A P,tripleRead_model A P]
  rfl
theorem depthFormAt_model (ρ:A.Env)(d w u v:PATerm):
    feval A ρ (depthFormAt d w u v)↔DepthFormGuard A P (teval A ρ d) (teval A ρ w) (teval A ρ u) (teval A ρ v):=by
  rw [depthFormAt,Arithmetic.substF_eval,depthForm_model A P]
  rfl

#print axioms tripleRead_model
#print axioms depthFormLocal_model
#print axioms depthFormTrace_model
#print axioms depthFormSigma
#print axioms depthFormAt_model
end ATG.PAResearch.L2765
