import ArithmeticND2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2733 ATG.PAResearch.L2741
set_option maxHeartbeats 3000000

-- Derive actual predecessor dichotomy from the explicit PA induction schema.
def predBody:DFormula:=dor (.eq (.var 0) .zero) (.ex (.eq (.var 1) (.succ (.var 0))))
theorem predAll:Nonempty (HilbertPA (.all predBody)):=by
  let zeroForm:=instAny predBody .zero
  have p0:Nonempty (HilbertPA zeroForm):=by
    change Nonempty (HilbertPA (dor (.eq .zero .zero) (.ex (.eq .zero (.succ (.var 0))))))
    obtain ⟨h⟩:=orLeftH (.eq .zero .zero) (.ex (.eq .zero (.succ (.var 0))))
    exact ⟨.mp h (.refl _)⟩
  have ps:Nonempty (HilbertPA (substF nextMap predBody)):=by
    change Nonempty (HilbertPA (dor (.eq (.succ (.var 0)) .zero) (.ex (.eq (.succ (.var 1)) (.succ (.var 0))))))
    let b:DFormula:=.eq (.succ (.var 1)) (.succ (.var 0))
    obtain ⟨hi⟩:=hilbert_ex_intro b (.var 0)
    have hinst:HilbertPA (instAny b (.var 0)):=.refl (.succ (.var 0))
    obtain ⟨ho⟩:=orRightH (.eq (.succ (.var 0)) .zero) (.ex b)
    exact ⟨.mp ho (.mp hi hinst)⟩
  obtain ⟨p⟩:=p0
  obtain ⟨q⟩:=ps
  have qs:HilbertPA (.all (.imp predBody (substF nextMap predBody))):=
    .all_intro (.mp (.k _ _) q)
  obtain ⟨hc⟩:=andIntroH zeroForm (.all (.imp predBody (substF nextMap predBody)))
  have hInd:HilbertPA (inductionSentence predBody):=.induction predBody
  exact ⟨.mp hInd (.mp (.mp hc p) qs)⟩

theorem dPred (Γ:DFormula)(t:PATerm):
    DProof Γ (dor (.eq t .zero) (.ex (.eq (liftT t) (.succ (.var 0))))) :=by
  obtain ⟨p⟩:=predAll
  have h:=HilbertPA.mp (.all_elim predBody t) p
  exact dClosed Γ ⟨by simpa [predBody,instAny,substF,substT,under,instMap,dor] using h⟩

theorem subst_raise (a:PATerm):substT (fun i=>.var (i+1)) a=liftT a:=by
  induction a <;> simp_all [substT,liftT]
theorem lift_eq (a b:PATerm):liftFormula (.eq a b)=.eq (liftT a) (liftT b):=by
  simp [liftFormula,substF,subst_raise]

theorem lift_dlt (a b:PATerm):
    liftFormula (dlt a b)=dlt (liftT a) (liftT b):=by
  simp only [liftFormula,dlt,substF,substT,under,L2621.subst_lift,subst_raise]

theorem lift_dor (f g:DFormula):liftFormula (dor f g)=dor (liftFormula f) (liftFormula g):=rfl

-- The predecessor witness d from a+d=t is either zero (a=t)
-- or successor (a<t). Actual existential elimination, no model theorem.
theorem dWitnessSplit (a d t:PATerm):
    DProof (.eq (.add a d) t) (dor (dlt a t) (.eq a t)):=by
  let Γ:DFormula:=.eq (.add a d) t
  let f:DFormula:=.eq d .zero
  let b:DFormula:=.eq (liftT d) (.succ (.var 0))
  have hp:DProof Γ (dor f (.ex b)):=dPred Γ d
  apply dOrCases hp
  · let G:=dand Γ f
    have he:DProof G (.eq (.add a d) t):=dLeft _ _
    have h0:DProof G (.eq d .zero):=dRight _ _
    have hadd:=dCongAddR a h0
    have ha:DProof G (.eq a t):=dTrans (dSym (dAddZero G a)) (dTrans (dSym hadd) he)
    exact dOrRight ha
  · let G:=dand Γ (.ex b)
    apply dExElim (dRight Γ (.ex b))
    let K:=dand (liftFormula G) b
    have he0:DProof K (liftFormula Γ):=dWeaken (dLeft (liftFormula Γ) (liftFormula (.ex b))) (dLeft _ _)
    have he:DProof K (.eq (.add (liftT a) (liftT d)) (liftT t)):=by
      simpa [Γ,lift_eq] using he0
    have hd:DProof K (.eq (liftT d) (.succ (.var 0))):=dRight _ _
    have hh:DProof K (.eq (.add (liftT a) (.succ (.var 0))) (liftT t)):=
      dTrans (dSym (dCongAddR (liftT a) hd)) he
    have he':DProof K (dlt (liftT a) (liftT t)):=by
      let body:DFormula:=.eq (.add (liftT (liftT a)) (.succ (.var 0))) (liftT (liftT t))
      have hbody:DProof K (instAny body (.var 0)):=by
        simpa [body,instAny,substF,substT,instMap,L2733.subst_lift] using hh
      exact dExIntro hbody
    rw [lift_dor,lift_dlt,lift_eq]
    exact dOrLeft he'

-- x<S t implies x<t or x=t, as a genuine object-language proof.
theorem actual_lt_split (a t:PATerm):Nonempty (HilbertPA
    (.imp (dlt a (.succ t)) (dor (dlt a t) (.eq a t)))):=by
  change DProof (dlt a (.succ t)) (dor (dlt a t) (.eq a t))
  unfold dlt at ⊢ 
  -- Avoid unfolding the occurrence on the right by changing it back.
  change DProof (.ex (.eq (.add (liftT a) (.succ (.var 0))) (.succ (liftT t))))
    (dor (dlt a t) (.eq a t))
  apply dExElim (dHyp _)
  let Γ:=dand (liftFormula (dlt a (.succ t)))
    (.eq (.add (liftT a) (.succ (.var 0))) (.succ (liftT t)))
  have h:DProof Γ (.eq (.add (liftT a) (.succ (.var 0))) (.succ (liftT t))):=dRight _ _
  have h':DProof Γ (.eq (.succ (.add (liftT a) (.var 0))) (.succ (liftT t))):=
    dTrans (dSym (dAddSucc Γ (liftT a) (.var 0))) h
  have he:=dMP (dSuccInj Γ (.add (liftT a) (.var 0)) (liftT t)) h'
  rw [lift_dor,lift_dlt,lift_eq]
  exact dWeaken (dWitnessSplit (liftT a) (.var 0) (liftT t)) he

#print axioms predAll
#print axioms dPred
#print axioms dWitnessSplit
#print axioms actual_lt_split
end ATG.PAResearch.L2757
