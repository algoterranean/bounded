import BoundWitness2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def witnessLeafAt (x:PATerm):DFormula:=dor (dualLeafAt x) (substF (oneMap x) witnessLeavesD)
noncomputable def witnessLeafAtSigma (x:PATerm):Sigma (witnessLeafAt x):=
  sigma_or (dualLeafAtSigma _) (sigma_subst _ witnessLeavesSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def WitnessNewLeafRel (c:A.α):Prop:=DualNewLeafRel A P c∨WitnessLeafRel A P c
theorem witnessLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (witnessLeafAt x)↔WitnessNewLeafRel A P (teval A ρ x):=by
  simp only [witnessLeafAt,Arithmetic.dor_eval,dualLeafAt_model A P,Arithmetic.substF_eval,witnessLeaves_model A P,WitnessNewLeafRel]
  rfl

noncomputable def witnessProofLocalD:DFormula:=dor (witnessLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def witnessProofLocalSigma:Sigma witnessProofLocalD:=
  sigma_or (witnessLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def WitnessProofLocalRel (k a b y:A.α):Prop:=
  WitnessNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem witnessProofLocalD_model (ρ:A.Env):feval A ρ witnessProofLocalD↔WitnessProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [witnessProofLocalD,Arithmetic.dor_eval,witnessLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,WitnessProofLocalRel]
  rfl

def witnessProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def witnessProofLocalAt (k a b y:PATerm):DFormula:=substF (witnessProofArgs4 k a b y) witnessProofLocalD
noncomputable def witnessProofLocalAtSigma (k a b y:PATerm):Sigma (witnessProofLocalAt k a b y):=sigma_subst _ witnessProofLocalSigma

theorem witnessProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (witnessProofLocalAt k a b y)↔WitnessProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [witnessProofLocalAt,Arithmetic.substF_eval,witnessProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def witnessProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (witnessProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def witnessProofTraceSigma:Sigma witnessProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (witnessProofLocalAtSigma _ _ _ _)))

def WitnessProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→WitnessProofLocalRel A P k a b (betaM A P a b k)

theorem witnessProofTraceD_model (ρ:A.Env):feval A ρ witnessProofTraceD↔WitnessProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [witnessProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,witnessProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧WitnessProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [WitnessProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def witnessProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) witnessProofTraceD
noncomputable def witnessProofTraceAtSigma (n a b:PATerm):Sigma (witnessProofTraceAt n a b):=sigma_subst _ witnessProofTraceSigma

theorem witnessProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (witnessProofTraceAt n a b)↔WitnessProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [witnessProofTraceAt,Arithmetic.substF_eval,witnessProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def WitnessProvTrace:DFormula:=
  .ex (.ex (.ex (dand (witnessProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def WitnessProvTrace_sigma:Sigma WitnessProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (witnessProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def WitnessProvRel (c:A.α):Prop:=∃n a b,WitnessProofTraceRel A P n a b∧betaM A P a b n=c

theorem WitnessProvTrace_model (ρ:A.Env):feval A ρ WitnessProvTrace↔WitnessProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,witnessProofTraceAt_model A P]
  change (∃n a b,WitnessProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [WitnessProvRel,eq_comm]

#print axioms witnessLeafAt_model
#print axioms witnessProofLocalD_model
#print axioms witnessProofTraceD_model
#print axioms WitnessProvTrace_sigma
#print axioms WitnessProvTrace_model
end ATG.PAResearch.L2765
