import ArithLeaves2725
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def newLeafAt (x:PATerm):DFormula:=dor (leafAt x) (substF (oneMap x) arithLeafD)
noncomputable def newLeafAtSigma (x:PATerm):Sigma (newLeafAt x):=
  sigma_or (leafAt_sigma _) (sigma_subst _ arithLeafSigma)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def NewLeafRel (c:A.α):Prop:=LeafRel A c∨ArithLeafRel A P c
theorem newLeafAt_model (ρ:A.Env)(x:PATerm):
    feval A ρ (newLeafAt x)↔NewLeafRel A P (teval A ρ x):=by
  simp only [newLeafAt,Arithmetic.dor_eval,leafAt_model,Arithmetic.substF_eval,arithLeaf_model A P,NewLeafRel]
  rfl

noncomputable def newLocalD:DFormula:=dor (newLeafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def newLocalSigma:Sigma newLocalD:=
  sigma_or (newLeafAtSigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

def NewLocalRel (k a b y:A.α):Prop:=
  NewLeafRel A P y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem newLocalD_model (ρ:A.Env):feval A ρ newLocalD↔NewLocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [newLocalD,Arithmetic.dor_eval,newLeafAt_model A P,mpD_model A P,genD_model A P,contraD_model A P,NewLocalRel]
  rfl

def newArgs4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def newLocalAt (k a b y:PATerm):DFormula:=substF (newArgs4 k a b y) newLocalD
noncomputable def newLocalAtSigma (k a b y:PATerm):Sigma (newLocalAt k a b y):=sigma_subst _ newLocalSigma

theorem newLocalAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (newLocalAt k a b y)↔NewLocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [newLocalAt,Arithmetic.substF_eval,newLocalD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def newTraceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (newLocalAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def newTraceSigma:Sigma newTraceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (newLocalAtSigma _ _ _ _)))

def NewTraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→NewLocalRel A P k a b (betaM A P a b k)

theorem newTraceD_model (ρ:A.Env):feval A ρ newTraceD↔NewTraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [newTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,newLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧NewLocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [NewTraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def newTraceAt (n a b:PATerm):DFormula:=substF (args3 n a b) newTraceD
noncomputable def newTraceAtSigma (n a b:PATerm):Sigma (newTraceAt n a b):=sigma_subst _ newTraceSigma

theorem newTraceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (newTraceAt n a b)↔NewTraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [newTraceAt,Arithmetic.substF_eval,newTraceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def NewProvTrace:DFormula:=
  .ex (.ex (.ex (dand (newTraceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def NewProvTrace_sigma:Sigma NewProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (newTraceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def NewProvRel (c:A.α):Prop:=∃n a b,NewTraceRel A P n a b∧betaM A P a b n=c

theorem NewProvTrace_model (ρ:A.Env):feval A ρ NewProvTrace↔NewProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,newTraceAt_model A P]
  change (∃n a b,NewTraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [NewProvRel,eq_comm]

#print axioms newLeafAt_model
#print axioms newLocalD_model
#print axioms newTraceD_model
#print axioms NewProvTrace_sigma
#print axioms NewProvTrace_model
end ATG.PAResearch.L2725
