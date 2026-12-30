import OrderLeaves2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def orderLeafAt (x:PATerm):DFormula:=dor (subLeafAt x) (substF (oneMap x) orderLeavesD)
noncomputable def orderLeafAtSigma (x:PATerm):Sigma (orderLeafAt x):=
  sigma_or (subLeafAtSigma _) (sigma_subst _ orderLeavesSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def OrderNewLeafRel (c:A.α):Prop:=SubNewLeafRel A P c∨OrderLeafRel A P c
theorem orderLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (orderLeafAt x)↔OrderNewLeafRel A P (teval A ρ x):=by
  simp only [orderLeafAt,Arithmetic.dor_eval,subLeafAt_model A P,Arithmetic.substF_eval,orderLeaves_model A P,OrderNewLeafRel]
  rfl

noncomputable def orderProofLocalD:DFormula:=dor (orderLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def orderProofLocalSigma:Sigma orderProofLocalD:=
  sigma_or (orderLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def OrderProofLocalRel (k a b y:A.α):Prop:=
  OrderNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem orderProofLocalD_model (ρ:A.Env):feval A ρ orderProofLocalD↔OrderProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [orderProofLocalD,Arithmetic.dor_eval,orderLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,OrderProofLocalRel]
  rfl

def orderProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def orderProofLocalAt (k a b y:PATerm):DFormula:=substF (orderProofArgs4 k a b y) orderProofLocalD
noncomputable def orderProofLocalAtSigma (k a b y:PATerm):Sigma (orderProofLocalAt k a b y):=sigma_subst _ orderProofLocalSigma

theorem orderProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (orderProofLocalAt k a b y)↔OrderProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [orderProofLocalAt,Arithmetic.substF_eval,orderProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def orderProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (orderProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def orderProofTraceSigma:Sigma orderProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (orderProofLocalAtSigma _ _ _ _)))

def OrderProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→OrderProofLocalRel A P k a b (betaM A P a b k)

theorem orderProofTraceD_model (ρ:A.Env):feval A ρ orderProofTraceD↔OrderProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [orderProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,orderProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧OrderProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [OrderProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def orderProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) orderProofTraceD
noncomputable def orderProofTraceAtSigma (n a b:PATerm):Sigma (orderProofTraceAt n a b):=sigma_subst _ orderProofTraceSigma

theorem orderProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (orderProofTraceAt n a b)↔OrderProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [orderProofTraceAt,Arithmetic.substF_eval,orderProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def OrderProvTrace:DFormula:=
  .ex (.ex (.ex (dand (orderProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def OrderProvTrace_sigma:Sigma OrderProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (orderProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def OrderProvRel (c:A.α):Prop:=∃n a b,OrderProofTraceRel A P n a b∧betaM A P a b n=c

theorem OrderProvTrace_model (ρ:A.Env):feval A ρ OrderProvTrace↔OrderProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,orderProofTraceAt_model A P]
  change (∃n a b,OrderProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [OrderProvRel,eq_comm]

#print axioms orderLeafAt_model
#print axioms orderProofLocalD_model
#print axioms orderProofTraceD_model
#print axioms OrderProvTrace_sigma
#print axioms OrderProvTrace_model
end ATG.PAResearch.L2781
