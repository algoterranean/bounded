import DualLeaf2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def dualLeafAt (x:PATerm):DFormula:=dor (boundLeafAt x) (substF (oneMap x) boundedDualD)
noncomputable def dualLeafAtSigma (x:PATerm):Sigma (dualLeafAt x):=
  sigma_or (boundLeafAtSigma _) (sigma_subst _ boundedDualSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def DualNewLeafRel (c:A.α):Prop:=BoundNewLeafRel A P c∨BoundedDualRel A P c
theorem dualLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (dualLeafAt x)↔DualNewLeafRel A P (teval A ρ x):=by
  simp only [dualLeafAt,Arithmetic.dor_eval,boundLeafAt_model A P,Arithmetic.substF_eval,boundedDual_model A P,DualNewLeafRel]
  rfl

noncomputable def dualProofLocalD:DFormula:=dor (dualLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def dualProofLocalSigma:Sigma dualProofLocalD:=
  sigma_or (dualLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def DualProofLocalRel (k a b y:A.α):Prop:=
  DualNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem dualProofLocalD_model (ρ:A.Env):feval A ρ dualProofLocalD↔DualProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [dualProofLocalD,Arithmetic.dor_eval,dualLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,DualProofLocalRel]
  rfl

def dualProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def dualProofLocalAt (k a b y:PATerm):DFormula:=substF (dualProofArgs4 k a b y) dualProofLocalD
noncomputable def dualProofLocalAtSigma (k a b y:PATerm):Sigma (dualProofLocalAt k a b y):=sigma_subst _ dualProofLocalSigma

theorem dualProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (dualProofLocalAt k a b y)↔DualProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [dualProofLocalAt,Arithmetic.substF_eval,dualProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def dualProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (dualProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def dualProofTraceSigma:Sigma dualProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (dualProofLocalAtSigma _ _ _ _)))

def DualProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→DualProofLocalRel A P k a b (betaM A P a b k)

theorem dualProofTraceD_model (ρ:A.Env):feval A ρ dualProofTraceD↔DualProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [dualProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,dualProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧DualProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [DualProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def dualProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) dualProofTraceD
noncomputable def dualProofTraceAtSigma (n a b:PATerm):Sigma (dualProofTraceAt n a b):=sigma_subst _ dualProofTraceSigma

theorem dualProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (dualProofTraceAt n a b)↔DualProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [dualProofTraceAt,Arithmetic.substF_eval,dualProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def DualProvTrace:DFormula:=
  .ex (.ex (.ex (dand (dualProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def DualProvTrace_sigma:Sigma DualProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (dualProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def DualProvRel (c:A.α):Prop:=∃n a b,DualProofTraceRel A P n a b∧betaM A P a b n=c

theorem DualProvTrace_model (ρ:A.Env):feval A ρ DualProvTrace↔DualProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,dualProofTraceAt_model A P]
  change (∃n a b,DualProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [DualProvRel,eq_comm]

#print axioms dualLeafAt_model
#print axioms dualProofLocalD_model
#print axioms dualProofTraceD_model
#print axioms DualProvTrace_sigma
#print axioms DualProvTrace_model
end ATG.PAResearch.L2757
