import GeneralEqualitySub2773
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def subLeafAt (x:PATerm):DFormula:=dor (generalLeafAt x) (substF (oneMap x) genEqSubD)
noncomputable def subLeafAtSigma (x:PATerm):Sigma (subLeafAt x):=
  sigma_or (generalLeafAtSigma _) (sigma_subst _ genEqSubSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def SubNewLeafRel (c:A.α):Prop:=GeneralNewLeafRel A P c∨GenEqSubRel A P c
theorem subLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (subLeafAt x)↔SubNewLeafRel A P (teval A ρ x):=by
  simp only [subLeafAt,Arithmetic.dor_eval,generalLeafAt_model A P,Arithmetic.substF_eval,genEqSub_model A P,SubNewLeafRel]
  rfl

noncomputable def subProofLocalD:DFormula:=dor (subLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def subProofLocalSigma:Sigma subProofLocalD:=
  sigma_or (subLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def SubProofLocalRel (k a b y:A.α):Prop:=
  SubNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem subProofLocalD_model (ρ:A.Env):feval A ρ subProofLocalD↔SubProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [subProofLocalD,Arithmetic.dor_eval,subLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,SubProofLocalRel]
  rfl

def subProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def subProofLocalAt (k a b y:PATerm):DFormula:=substF (subProofArgs4 k a b y) subProofLocalD
noncomputable def subProofLocalAtSigma (k a b y:PATerm):Sigma (subProofLocalAt k a b y):=sigma_subst _ subProofLocalSigma

theorem subProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (subProofLocalAt k a b y)↔SubProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [subProofLocalAt,Arithmetic.substF_eval,subProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def subProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (subProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def subProofTraceSigma:Sigma subProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (subProofLocalAtSigma _ _ _ _)))

def SubProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→SubProofLocalRel A P k a b (betaM A P a b k)

theorem subProofTraceD_model (ρ:A.Env):feval A ρ subProofTraceD↔SubProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [subProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,subProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧SubProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [SubProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def subProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) subProofTraceD
noncomputable def subProofTraceAtSigma (n a b:PATerm):Sigma (subProofTraceAt n a b):=sigma_subst _ subProofTraceSigma

theorem subProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (subProofTraceAt n a b)↔SubProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [subProofTraceAt,Arithmetic.substF_eval,subProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def SubProvTrace:DFormula:=
  .ex (.ex (.ex (dand (subProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def SubProvTrace_sigma:Sigma SubProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (subProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def SubProvRel (c:A.α):Prop:=∃n a b,SubProofTraceRel A P n a b∧betaM A P a b n=c

theorem SubProvTrace_model (ρ:A.Env):feval A ρ SubProvTrace↔SubProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,subProofTraceAt_model A P]
  change (∃n a b,SubProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [SubProvRel,eq_comm]

#print axioms subLeafAt_model
#print axioms subProofLocalD_model
#print axioms subProofTraceD_model
#print axioms SubProvTrace_sigma
#print axioms SubProvTrace_model
end ATG.PAResearch.L2781
