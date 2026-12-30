import BoundedLeaves2749
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def boundLeafAt (x:PATerm):DFormula:=dor (quantLeafAt x) (substF (oneMap x) boundedLeavesD)
noncomputable def boundLeafAtSigma (x:PATerm):Sigma (boundLeafAt x):=
  sigma_or (quantLeafAtSigma _) (sigma_subst _ boundedLeavesSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def BoundNewLeafRel (c:A.α):Prop:=QuantNewLeafRel A P c∨BoundedLeafRel A P c
theorem boundLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (boundLeafAt x)↔BoundNewLeafRel A P (teval A ρ x):=by
  simp only [boundLeafAt,Arithmetic.dor_eval,quantLeafAt_model A P,Arithmetic.substF_eval,boundedLeaves_model A P,BoundNewLeafRel]
  rfl

noncomputable def boundProofLocalD:DFormula:=dor (boundLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def boundProofLocalSigma:Sigma boundProofLocalD:=
  sigma_or (boundLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def BoundProofLocalRel (k a b y:A.α):Prop:=
  BoundNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem boundProofLocalD_model (ρ:A.Env):feval A ρ boundProofLocalD↔BoundProofLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [boundProofLocalD,Arithmetic.dor_eval,boundLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,BoundProofLocalRel]
  rfl

def boundProofArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def boundProofLocalAt (k a b y:PATerm):DFormula:=substF (boundProofArgs4 k a b y) boundProofLocalD
noncomputable def boundProofLocalAtSigma (k a b y:PATerm):Sigma (boundProofLocalAt k a b y):=sigma_subst _ boundProofLocalSigma

theorem boundProofLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (boundProofLocalAt k a b y)↔BoundProofLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [boundProofLocalAt,Arithmetic.substF_eval,boundProofLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def boundProofTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (boundProofLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def boundProofTraceSigma:Sigma boundProofTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (boundProofLocalAtSigma _ _ _ _)))

def BoundProofTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→BoundProofLocalRel A P k a b (betaM A P a b k)

theorem boundProofTraceD_model (ρ:A.Env):feval A ρ boundProofTraceD↔BoundProofTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [boundProofTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,boundProofLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧BoundProofLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [BoundProofTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def boundProofTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) boundProofTraceD
noncomputable def boundProofTraceAtSigma (n a b:PATerm):Sigma (boundProofTraceAt n a b):=sigma_subst _ boundProofTraceSigma

theorem boundProofTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (boundProofTraceAt n a b)↔BoundProofTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [boundProofTraceAt,Arithmetic.substF_eval,boundProofTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def BoundProvTrace:DFormula:=
  .ex (.ex (.ex (dand (boundProofTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def BoundProvTrace_sigma:Sigma BoundProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (boundProofTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def BoundProvRel (c:A.α):Prop:=∃n a b,BoundProofTraceRel A P n a b∧betaM A P a b n=c

theorem BoundProvTrace_model (ρ:A.Env):feval A ρ BoundProvTrace↔BoundProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,boundProofTraceAt_model A P]
  change (∃n a b,BoundProofTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [BoundProvRel,eq_comm]

#print axioms boundLeafAt_model
#print axioms boundProofLocalD_model
#print axioms boundProofTraceD_model
#print axioms BoundProvTrace_sigma
#print axioms BoundProvTrace_model
end ATG.PAResearch.L2749
