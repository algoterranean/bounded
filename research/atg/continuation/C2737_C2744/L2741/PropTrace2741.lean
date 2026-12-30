import PropLeaves2733
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def propLeafAt (x:PATerm):DFormula:=dor (eqLeafAt x) (substF (oneMap x) propProofLeavesD)
noncomputable def propLeafAtSigma (x:PATerm):Sigma (propLeafAt x):=
  sigma_or (eqLeafAtSigma _) (sigma_subst _ propProofLeavesSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def PropNewLeafRel (c:A.α):Prop:=EqNewLeafRel A P c∨PropProofLeafRel A P c
theorem propLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (propLeafAt x)↔PropNewLeafRel A P (teval A ρ x):=by
  simp only [propLeafAt,Arithmetic.dor_eval,eqLeafAt_model A P,Arithmetic.substF_eval,propProofLeaves_model A P,PropNewLeafRel]
  rfl

noncomputable def propProofLocalD:DFormula:=dor (propLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def propProofLocalSigma:Sigma propProofLocalD:=
  sigma_or (propLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def PropProofLocalRel (k a b y:A.α):Prop:=
  PropNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem propProofLocalD_model (ρ:A.Env):feval A ρ propProofLocalD↔PropProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [propProofLocalD,Arithmetic.dor_eval,propLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,PropProofLocalRel]
  rfl

def propProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def propProofLocalAt (k a b y:PATerm):DFormula:=substF (propProofArgs4 k a b y) propProofLocalD
noncomputable def propProofLocalAtSigma (k a b y:PATerm):Sigma (propProofLocalAt k a b y):=sigma_subst _ propProofLocalSigma

theorem propProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (propProofLocalAt k a b y)↔PropProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [propProofLocalAt,Arithmetic.substF_eval,propProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def propProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (propProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def propProofTraceSigma:Sigma propProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (propProofLocalAtSigma _ _ _ _)))

def PropProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→PropProofLocalRel A P k a b (betaM A P a b k)

theorem propProofTraceD_model (ρ:A.Env):feval A ρ propProofTraceD↔PropProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [propProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,propProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧PropProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [PropProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def propProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) propProofTraceD
noncomputable def propProofTraceAtSigma (n a b:PATerm):Sigma (propProofTraceAt n a b):=sigma_subst _ propProofTraceSigma

theorem propProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (propProofTraceAt n a b)↔PropProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [propProofTraceAt,Arithmetic.substF_eval,propProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def PropProvTrace:DFormula:=
  .ex (.ex (.ex (dand (propProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def PropProvTrace_sigma:Sigma PropProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (propProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def PropProvRel (c:A.α):Prop:=∃n a b,PropProofTraceRel A P n a b∧betaM A P a b n=c

theorem PropProvTrace_model (ρ:A.Env):feval A ρ PropProvTrace↔PropProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,propProofTraceAt_model A P]
  change (∃n a b,PropProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [PropProvRel,eq_comm]

#print axioms propLeafAt_model
#print axioms propProofLocalD_model
#print axioms propProofTraceD_model
#print axioms PropProvTrace_sigma
#print axioms PropProvTrace_model
end ATG.PAResearch.L2741
