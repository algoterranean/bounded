import Leaf2717
namespace ATG.PAResearch.L2717
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2701
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def pairT (a b:PATerm):PATerm:=
  .add (.mul (.succ (.add a b)) (.succ (.add a b))) b
def impT (a b:PATerm):PATerm:=.succ (.mul (PATerm.numeral 5) (pairT a b))
def negT (a:PATerm):PATerm:=.add (.mul (PATerm.numeral 5) a) (PATerm.numeral 2)
def allT (a:PATerm):PATerm:=.add (.mul (PATerm.numeral 5) a) (PATerm.numeral 3)

def numM (A:Arithmetic):Nat→A.α
  | 0=>A.zero
  | n+1=>A.succ (numM A n)
def pairM (A:Arithmetic)(a b:A.α):A.α:=
  A.add (A.mul (A.succ (A.add a b)) (A.succ (A.add a b))) b
def impM (A:Arithmetic)(a b:A.α):A.α:=A.succ (A.mul (numM A 5) (pairM A a b))
def negM (A:Arithmetic)(a:A.α):A.α:=A.add (A.mul (numM A 5) a) (numM A 2)
def allM (A:Arithmetic)(a:A.α):A.α:=A.add (A.mul (numM A 5) a) (numM A 3)

theorem numeralM_eval (A:Arithmetic)(ρ:A.Env)(n:Nat):teval A ρ (PATerm.numeral n)=numM A n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg A.succ ih
theorem impT_eval (A:Arithmetic)(ρ:A.Env)(a b:PATerm):
    teval A ρ (impT a b)=impM A (teval A ρ a) (teval A ρ b):=rfl
theorem negT_eval (A:Arithmetic)(ρ:A.Env)(a:PATerm):teval A ρ (negT a)=negM A (teval A ρ a):=rfl
theorem allT_eval (A:Arithmetic)(ρ:A.Env)(a:PATerm):teval A ρ (allT a)=allM A (teval A ρ a):=rfl

-- Env [k,a,b,y]. The MP branch binds i,j,f in that order;
-- the new env is [f,j,i,k,a,b,y].
def mpD:DFormula:=
  .ex (.ex (.ex (dand (dlt (.var 2) (.var 3))
    (dand (dlt (.var 1) (.var 3))
      (dand (dbeta (.var 4) (.var 5) (.var 2) (impT (.var 0) (.var 6)))
        (dbeta (.var 4) (.var 5) (.var 1) (.var 0)))))))
def mpSigma:Sigma mpD:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (sigma_of_bounded (.lt _ _)) (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _))))))

-- Env [f,i,k,a,b,y].
def genD:DFormula:=
  .ex (.ex (dand (dlt (.var 1) (.var 2))
    (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
      (.eq (.var 5) (allT (.var 0))))))
def genSigma:Sigma genD:=
  sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (sigma_beta _ _ _ _) (sigma_of_bounded (.eq _ _)))))

-- Env [g,f,i,k,a,b,y].
def contraD:DFormula:=
  .ex (.ex (.ex (dand (dlt (.var 2) (.var 3))
    (dand (dbeta (.var 4) (.var 5) (.var 2) (impT (.var 1) (.var 0)))
      (.eq (.var 6) (impT (negT (.var 0)) (negT (.var 1))))))))
def contraSigma:Sigma contraD:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (sigma_of_bounded (.lt _ _))
    (sigma_and (sigma_beta _ _ _ _) (sigma_of_bounded (.eq _ _))))))

noncomputable def localD:DFormula:=dor (leafAt (.var 3)) (dor mpD (dor genD contraD))
noncomputable def localSigma:Sigma localD:=
  sigma_or (leafAt_sigma _) (sigma_or mpSigma (sigma_or genSigma contraSigma))

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def MPRel (k a b y:A.α):Prop:=
  ∃i j f,ltP A i k∧ltP A j k∧betaM A P a b i=impM A f y∧betaM A P a b j=f
def GenRel (k a b y:A.α):Prop:=
  ∃i f,ltP A i k∧betaM A P a b i=f∧y=allM A f
def ContraRel (k a b y:A.α):Prop:=
  ∃i f g,ltP A i k∧betaM A P a b i=impM A f g∧y=impM A (negM A g) (negM A f)
def LocalRel (k a b y:A.α):Prop:=
  LeafRel A y∨MPRel A P k a b y∨GenRel A P k a b y∨ContraRel A P k a b y

theorem mpD_model (ρ:A.Env):feval A ρ mpD↔MPRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃i j f,feval A (push f (push j (push i ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,betaAt_model A P,impT_eval]
  change (∃i j f,ltP A i (ρ 0)∧ltP A j (ρ 0)∧impM A f (ρ 3)=betaM A P (ρ 1) (ρ 2) i∧f=betaM A P (ρ 1) (ρ 2) j)↔_
  simp only [MPRel,eq_comm]

theorem genD_model (ρ:A.Env):feval A ρ genD↔GenRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃i f,feval A (push f (push i ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,betaAt_model A P]
  change (∃i f,ltP A i (ρ 0)∧f=betaM A P (ρ 1) (ρ 2) i∧ρ 3=allM A f)↔_
  simp only [GenRel,eq_comm]

theorem contraD_model (ρ:A.Env):feval A ρ contraD↔ContraRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  change (∃i f g,feval A (push g (push f (push i ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dlt_eval_pure,betaAt_model A P,impT_eval]
  change (∃i f g,ltP A i (ρ 0)∧impM A f g=betaM A P (ρ 1) (ρ 2) i∧ρ 3=impM A (negM A g) (negM A f))↔_
  simp only [ContraRel,eq_comm]

theorem localD_model (ρ:A.Env):feval A ρ localD↔LocalRel A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  simp only [localD,Arithmetic.dor_eval,leafAt_model,mpD_model A P,genD_model A P,contraD_model A P,LocalRel]
  rfl

def args4 (a b c d:PATerm):TS
  | 0=>a | 1=>b | 2=>c | 3=>d | _=>.zero
noncomputable def localAt (k a b y:PATerm):DFormula:=substF (args4 k a b y) localD
noncomputable def localAtSigma (k a b y:PATerm):Sigma (localAt k a b y):=sigma_subst _ localSigma

theorem localAt_model (ρ:A.Env)(k a b y:PATerm):
    feval A ρ (localAt k a b y)↔LocalRel A P (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ y):=by
  rw [localAt,Arithmetic.substF_eval,localD_model]
  rfl

-- Env [n,a,b], bind k then y, [y,k,n,a,b].
noncomputable def traceD:DFormula:=
  dallBelow (.succ (.var 0)) (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (localAt (.var 1) (.var 3) (.var 4) (.var 0))))
noncomputable def traceSigma:Sigma traceD:=
  sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (localAtSigma _ _ _ _)))

def TraceRel (n a b:A.α):Prop:=
  ∀k,leP A k n→LocalRel A P k a b (betaM A P a b k)

theorem traceD_model (ρ:A.Env):feval A ρ traceD↔TraceRel A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [traceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,feval A (push y (push k ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,localAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃y,y=betaM A P (ρ 1) (ρ 2) k∧LocalRel A P k (ρ 1) (ρ 2) y)↔_
  simp only [TraceRel,lt_succ_le A C,exists_eq_left]

noncomputable def traceAt (n a b:PATerm):DFormula:=substF (args3 n a b) traceD
noncomputable def traceAtSigma (n a b:PATerm):Sigma (traceAt n a b):=sigma_subst _ traceSigma

theorem traceAt_model (ρ:A.Env)(n a b:PATerm):
    feval A ρ (traceAt n a b)↔TraceRel A P (teval A ρ n) (teval A ρ a) (teval A ρ b):=by
  rw [traceAt,Arithmetic.substF_eval,traceD_model]
  rfl

-- Env [c] bind n,a,b -> [b,a,n,c].
noncomputable def ProvTrace:DFormula:=
  .ex (.ex (.ex (dand (traceAt (.var 2) (.var 1) (.var 0))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
noncomputable def ProvTrace_sigma:Sigma ProvTrace:=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (traceAtSigma _ _ _) (sigma_beta _ _ _ _))))

def ProvRel (c:A.α):Prop:=∃n a b,TraceRel A P n a b∧betaM A P a b n=c

theorem ProvTrace_model (ρ:A.Env):feval A ρ ProvTrace↔ProvRel A P (ρ 0):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,traceAt_model A P]
  change (∃n a b,TraceRel A P n a b∧ρ 0=betaM A P a b n)↔_
  simp only [ProvRel,eq_comm]

#print axioms mpD_model
#print axioms genD_model
#print axioms contraD_model
#print axioms localD_model
#print axioms traceD_model
#print axioms ProvTrace_sigma
#print axioms ProvTrace_model
end ATG.PAResearch.L2717
