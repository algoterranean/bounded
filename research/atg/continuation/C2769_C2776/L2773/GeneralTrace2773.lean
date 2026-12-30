import GeneralStandardLeaves2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def generalLeafAt (x:PATerm):DFormula:=dor (witnessLeafAt x) (substF (oneMap x) generalLeafD)
noncomputable def generalLeafAtSigma (x:PATerm):Sigma (generalLeafAt x):=
  sigma_or (witnessLeafAtSigma _) (sigma_subst _ generalLeafSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def GeneralNewLeafRel (c:A.α):Prop:=WitnessNewLeafRel A P c∨GeneralLeafRel A P c
theorem generalLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (generalLeafAt x)↔GeneralNewLeafRel A P (teval A ρ x):=by
  simp only [generalLeafAt,Arithmetic.dor_eval,witnessLeafAt_model A P,Arithmetic.substF_eval,generalLeaf_model A P,GeneralNewLeafRel]
  rfl

noncomputable def generalProofLocalD:DFormula:=dor (generalLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def generalProofLocalSigma:Sigma generalProofLocalD:=
  sigma_or (generalLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def GeneralProofLocalRel (k a b y:A.α):Prop:=
  GeneralNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem generalProofLocalD_model (ρ:A.Env):feval A ρ generalProofLocalD↔GeneralProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [generalProofLocalD,Arithmetic.dor_eval,generalLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,GeneralProofLocalRel]
  rfl

def generalProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def generalProofLocalAt (k a b y:PATerm):DFormula:=substF (generalProofArgs4 k a b y) generalProofLocalD
noncomputable def generalProofLocalAtSigma (k a b y:PATerm):Sigma (generalProofLocalAt k a b y):=sigma_subst _ generalProofLocalSigma

theorem generalProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (generalProofLocalAt k a b y)↔GeneralProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [generalProofLocalAt,Arithmetic.substF_eval,generalProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def generalProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (generalProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def generalProofTraceSigma:Sigma generalProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (generalProofLocalAtSigma _ _ _ _)))

def GeneralProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→GeneralProofLocalRel A P k a b (betaM A P a b k)

theorem generalProofTraceD_model (ρ:A.Env):feval A ρ generalProofTraceD↔GeneralProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [generalProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,generalProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧GeneralProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [GeneralProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def generalProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) generalProofTraceD
noncomputable def generalProofTraceAtSigma (n a b:PATerm):Sigma (generalProofTraceAt n a b):=sigma_subst _ generalProofTraceSigma

theorem generalProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (generalProofTraceAt n a b)↔GeneralProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [generalProofTraceAt,Arithmetic.substF_eval,generalProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def GeneralProvTrace:DFormula:=
  .ex (.ex (.ex (dand (generalProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def GeneralProvTrace_sigma:Sigma GeneralProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (generalProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def GeneralProvRel (c:A.α):Prop:=∃n a b,GeneralProofTraceRel A P n a b∧betaM A P a b n=c

theorem GeneralProvTrace_model (ρ:A.Env):feval A ρ GeneralProvTrace↔GeneralProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,generalProofTraceAt_model A P]
  change (∃n a b,GeneralProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [GeneralProvRel,eq_comm]

#print axioms generalLeafAt_model
#print axioms generalProofLocalD_model
#print axioms generalProofTraceD_model
#print axioms GeneralProvTrace_sigma
#print axioms GeneralProvTrace_model
end ATG.PAResearch.L2773
