import QuantifierLeaves2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def quantLeafAt (x:PATerm):DFormula:=dor (propLeafAt x) (substF (oneMap x) quantLeavesD)
noncomputable def quantLeafAtSigma (x:PATerm):Sigma (quantLeafAt x):=
  sigma_or (propLeafAtSigma _) (sigma_subst _ quantLeavesSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def QuantNewLeafRel (c:A.α):Prop:=PropNewLeafRel A P c∨QuantLeafRel A P c
theorem quantLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (quantLeafAt x)↔QuantNewLeafRel A P (teval A ρ x):=by
  simp only [quantLeafAt,Arithmetic.dor_eval,propLeafAt_model A P,Arithmetic.substF_eval,quantLeaves_model A P,QuantNewLeafRel]
  rfl

noncomputable def quantProofLocalD:DFormula:=dor (quantLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def quantProofLocalSigma:Sigma quantProofLocalD:=
  sigma_or (quantLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def QuantProofLocalRel (k a b y:A.α):Prop:=
  QuantNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem quantProofLocalD_model (ρ:A.Env):feval A ρ quantProofLocalD↔QuantProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [quantProofLocalD,Arithmetic.dor_eval,quantLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,QuantProofLocalRel]
  rfl

def quantProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def quantProofLocalAt (k a b y:PATerm):DFormula:=substF (quantProofArgs4 k a b y) quantProofLocalD
noncomputable def quantProofLocalAtSigma (k a b y:PATerm):Sigma (quantProofLocalAt k a b y):=sigma_subst _ quantProofLocalSigma

theorem quantProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (quantProofLocalAt k a b y)↔QuantProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [quantProofLocalAt,Arithmetic.substF_eval,quantProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def quantProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (quantProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def quantProofTraceSigma:Sigma quantProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (quantProofLocalAtSigma _ _ _ _)))

def QuantProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→QuantProofLocalRel A P k a b (betaM A P a b k)

theorem quantProofTraceD_model (ρ:A.Env):feval A ρ quantProofTraceD↔QuantProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [quantProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,quantProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧QuantProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [QuantProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def quantProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) quantProofTraceD
noncomputable def quantProofTraceAtSigma (n a b:PATerm):Sigma (quantProofTraceAt n a b):=sigma_subst _ quantProofTraceSigma

theorem quantProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (quantProofTraceAt n a b)↔QuantProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [quantProofTraceAt,Arithmetic.substF_eval,quantProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def QuantProvTrace:DFormula:=
  .ex (.ex (.ex (dand (quantProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def QuantProvTrace_sigma:Sigma QuantProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (quantProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def QuantProvRel (c:A.α):Prop:=∃n a b,QuantProofTraceRel A P n a b∧betaM A P a b n=c

theorem QuantProvTrace_model (ρ:A.Env):feval A ρ QuantProvTrace↔QuantProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,quantProofTraceAt_model A P]
  change (∃n a b,QuantProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [QuantProvRel,eq_comm]

#print axioms quantLeafAt_model
#print axioms quantProofLocalD_model
#print axioms quantProofTraceD_model
#print axioms QuantProvTrace_sigma
#print axioms QuantProvTrace_model
end ATG.PAResearch.L2741
