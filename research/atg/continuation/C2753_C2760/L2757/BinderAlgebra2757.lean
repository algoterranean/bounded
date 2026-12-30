import OrderSplit2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2733 ATG.PAResearch.L2741
set_option maxHeartbeats 3000000

theorem substT_comp (s t:TS)(a:PATerm):substT s (substT t a)=substT (fun i=>substT s (t i)) a:=by
  induction a <;> simp_all [substT]

theorem under_comp (s t:TS):
    (fun i=>substT (under s) (under t i))=under (fun i=>substT s (t i)):=by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact L2621.subst_lift s (t i)

theorem substF_comp (s t:TS)(f:DFormula):substF s (substF t f)=substF (fun i=>substT s (t i)) f:=by
  induction f generalizing s t with
  | eq a b=>exact congrArg₂ DFormula.eq (substT_comp s t a) (substT_comp s t b)
  | neg f ih=>exact congrArg DFormula.neg (ih s t)
  | imp f g ih jh=>exact congrArg₂ DFormula.imp (ih s t) (jh s t)
  | all f ih=>
    change DFormula.all (substF (under s) (substF (under t) f))=_
    rw [ih,under_comp];rfl
  | ex f ih=>
    change DFormula.ex (substF (under s) (substF (under t) f))=_
    rw [ih,under_comp];rfl

theorem substT_id (t:PATerm):substT PATerm.var t=t:=by
  induction t <;> simp_all [substT]
theorem substF_id (f:DFormula):substF PATerm.var f=f:=by
  have hu:under PATerm.var=PATerm.var:=by funext i;cases i<;>rfl
  induction f <;> simp_all [substF,substT_id,hu]

def shiftedBody (f:DFormula):DFormula:=substF (under (fun i=>.var (i+1))) f
theorem instantiate_shifted_self (f:DFormula):instAny (shiftedBody f) (.var 0)=f:=by
  rw [instAny,shiftedBody,substF_comp]
  have he:(fun i=>substT (instMap (.var 0)) (under (fun i=>.var (i+1)) i))=PATerm.var:=by
    funext i;cases i <;> rfl
  rw [he,substF_id]

theorem instantiate_shifted_lift (f:DFormula)(t:PATerm):
    instAny (shiftedBody f) (liftT t)=liftFormula (instAny f t):=by
  rw [instAny,shiftedBody,substF_comp,liftFormula,instAny,substF_comp]
  congr 1
  funext i
  cases i with
  | zero=>exact (subst_raise t).symm
  | succ i=>rfl

-- Under the lifted bounded universal premise, the current free x may
-- instantiate it, provided its genuine strict-bound guard holds.
theorem boundUse (f:DFormula)(t:PATerm):
    DProof (dand (liftFormula (dallBelow t f)) (dlt (.var 0) (liftT t))) f:=by
  let Γ:=dand (liftFormula (dallBelow t f)) (dlt (.var 0) (liftT t))
  have hneg:DProof Γ (.neg (.neg f)):=by
    apply dNotIntro
    let K:=dand Γ (.neg f)
    have hG:DProof K Γ:=dLeft _ _
    have hb:DProof K (liftFormula (dallBelow t f)):=dWeaken (dLeft _ _) hG
    have ht:DProof K (dlt (.var 0) (liftT t)):=dWeaken (dRight _ _) hG
    have hn:DProof K (.neg f):=dRight _ _
    let body:=dand (dlt (.var 0) (liftT t)) (.neg f)
    have hp:DProof K (instAny (shiftedBody body) (.var 0)):=by
      rw [instantiate_shifted_self]
      exact dAnd ht hn
    have he:DProof K (.ex (shiftedBody body)):=dExIntro hp
    have hnot:DProof K (.neg (.ex (shiftedBody body))):=hb
    exact dFalse he hnot
  exact dMP (dClosed Γ (hilbert_dn f)) hneg

-- Actual equality substitution transports a proof of the closed-numeral
-- instance (lifted into current x context) to the open body.
theorem boundEqualUse (f:DFormula)(t:PATerm):
    DProof (dand (liftFormula (instAny f t)) (.eq (.var 0) (liftT t))) f:=by
  let Γ:=dand (liftFormula (instAny f t)) (.eq (.var 0) (liftT t))
  have he:DProof Γ (.eq (liftT t) (.var 0)):=dSym (dRight _ _)
  have hp:DProof Γ (instAny (shiftedBody f) (liftT t)):=by
    rw [instantiate_shifted_lift]
    exact dLeft _ _
  have hs:DProof Γ (.imp (.eq (liftT t) (.var 0))
      (.imp (instAny (shiftedBody f) (liftT t)) (instAny (shiftedBody f) (.var 0)))):=
    dClosed Γ ⟨.eq_sub (shiftedBody f) (liftT t) (.var 0)⟩
  have hout:=dMP (dMP hs he) hp
  rwa [instantiate_shifted_self] at hout

-- Second exact missing bounded schema: actual old Hilbert derivation.
-- The derivation works for every term t (closed not needed here).
theorem actual_bound_step (f:DFormula)(t:PATerm):
    Nonempty (HilbertPA (.imp (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f)) )):=by
  change DProof (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f))
  apply dImpIntro
  unfold dallBelow dexBelow at ⊢
  change DProof (dand (dallBelow t f) (instAny f t))
    (.neg (.ex (dand (dlt (.var 0) (.succ (liftT t))) (.neg f))))
  apply dNotEx
  let Γ:=dand (dallBelow t f) (instAny f t)
  let G:=dand (liftFormula Γ) (dand (dlt (.var 0) (.succ (liftT t))) (.neg f))
  have hΓ:DProof G (liftFormula Γ):=dLeft _ _
  have hbound:DProof G (liftFormula (dallBelow t f)):=
    dWeaken (dLeft (liftFormula (dallBelow t f)) (liftFormula (instAny f t))) hΓ
  have hinst:DProof G (liftFormula (instAny f t)):=
    dWeaken (dRight (liftFormula (dallBelow t f)) (liftFormula (instAny f t))) hΓ
  have hlt:DProof G (dlt (.var 0) (.succ (liftT t))):=dWeaken (dLeft _ _) (dRight _ _)
  have hn:DProof G (.neg f):=dWeaken (dRight _ _) (dRight _ _)
  have hsplit:DProof G (dor (dlt (.var 0) (liftT t)) (.eq (.var 0) (liftT t))):=
    dMP (dClosed G (actual_lt_split (.var 0) (liftT t))) hlt
  have hf:DProof G f:=by
    apply dOrCases hsplit
    · exact dWeaken (boundUse f t) (dAnd (dWeaken hbound (dLeft _ _)) (dRight _ _))
    · exact dWeaken (boundEqualUse f t) (dAnd (dWeaken hinst (dLeft _ _)) (dRight _ _))
  exact dFalse hf hn

#print axioms substF_comp
#print axioms instantiate_shifted_self
#print axioms instantiate_shifted_lift
#print axioms boundUse
#print axioms boundEqualUse
#print axioms actual_bound_step
end ATG.PAResearch.L2757
