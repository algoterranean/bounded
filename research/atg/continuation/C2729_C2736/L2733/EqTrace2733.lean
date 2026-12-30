import EqLeaves2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def eqLeafAt (x:PATerm):DFormula:=dor (newLeafAt x) (substF (oneMap x) eqLeavesD)
noncomputable def eqLeafAtSigma (x:PATerm):Sigma (eqLeafAt x):=
  sigma_or (newLeafAtSigma _) (sigma_subst _ eqLeavesSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def EqNewLeafRel (c:A.α):Prop:=NewLeafRel A P c∨EqLeafRel A P c
theorem eqLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (eqLeafAt x)↔EqNewLeafRel A P (teval A ρ x):=by
  simp only [eqLeafAt,Arithmetic.dor_eval,newLeafAt_model A P,Arithmetic.substF_eval,eqLeaves_model A P,EqNewLeafRel]
  rfl

noncomputable def eqLocalD:DFormula:=dor (eqLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def eqLocalSigma:Sigma eqLocalD:=
  sigma_or (eqLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def EqLocalRel (k a b y:A.α):Prop:=
  EqNewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem eqLocalD_model (ρ:A.Env):feval A ρ eqLocalD↔EqLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [eqLocalD,Arithmetic.dor_eval,eqLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,EqLocalRel]
  rfl

def eqArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def eqLocalAt (k a b y:PATerm):DFormula:=substF (eqArgs4 k a b y) eqLocalD
noncomputable def eqLocalAtSigma (k a b y:PATerm):Sigma (eqLocalAt k a b y):=sigma_subst _ eqLocalSigma

theorem eqLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (eqLocalAt k a b y)↔EqLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [eqLocalAt,Arithmetic.substF_eval,eqLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def eqTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (eqLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def eqTraceSigma:Sigma eqTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (eqLocalAtSigma _ _ _ _)))

def EqTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→EqLocalRel A P k a b (betaM A P a b k)

theorem eqTraceD_model (ρ:A.Env):feval A ρ eqTraceD↔EqTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [eqTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,eqLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧EqLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [EqTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def eqTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) eqTraceD
noncomputable def eqTraceAtSigma (n a b:PATerm):Sigma (eqTraceAt n a b):=sigma_subst _ eqTraceSigma

theorem eqTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (eqTraceAt n a b)↔EqTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [eqTraceAt,Arithmetic.substF_eval,eqTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def EqProvTrace:DFormula:=
  .ex (.ex (.ex (dand (eqTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def EqProvTrace_sigma:Sigma EqProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (eqTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def EqProvRel (c:A.α):Prop:=∃n a b,EqTraceRel A P n a b∧betaM A P a b n=c

theorem EqProvTrace_model (ρ:A.Env):feval A ρ EqProvTrace↔EqProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,eqTraceAt_model A P]
  change (∃n a b,EqTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [EqProvRel,eq_comm]

#print axioms eqLeafAt_model
#print axioms eqLocalD_model
#print axioms eqTraceD_model
#print axioms EqProvTrace_sigma
#print axioms EqProvTrace_model
end ATG.PAResearch.L2733
