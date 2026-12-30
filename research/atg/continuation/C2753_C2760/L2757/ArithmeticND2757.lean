import HilbertND2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2733 ATG.PAResearch.L2741
set_option maxHeartbeats 3000000

theorem dSym {Γ:DFormula}{a b:PATerm}(h:DProof Γ (.eq a b)):DProof Γ (.eq b a):=
  dMP (dClosed Γ (hilbert_eq_sym a b)) h
theorem dTrans {Γ:DFormula}{a b c:PATerm}(h:DProof Γ (.eq a b))(h':DProof Γ (.eq b c)):DProof Γ (.eq a c):=
  dMP (dMP (dClosed Γ (hilbert_eq_trans a b c)) h) h'
theorem dRefl (Γ:DFormula)(a:PATerm):DProof Γ (.eq a a):=dClosed Γ ⟨.refl _⟩

theorem dAddZero (Γ:DFormula)(a:PATerm):DProof Γ (.eq (.add a .zero) a):=
  dClosed Γ ⟨.mp (.all_elim _ a) (.peano peanoAdd0 (by simp [PeanoAxioms]))⟩

theorem dNoZero (Γ:DFormula)(a:PATerm):DProof Γ (.neg (.eq (.succ a) .zero)):=
  dClosed Γ ⟨.mp (.all_elim _ a) (.peano peano0 (by simp [PeanoAxioms]))⟩

theorem dAddSucc (Γ:DFormula)(a b:PATerm):DProof Γ (.eq (.add a (.succ b)) (.succ (.add a b))):=by
  let body:DFormula:=.all (.eq (.add (.var 1) (.succ (.var 0))) (.succ (.add (.var 1) (.var 0))))
  have p:HilbertPA (instAny body a):=.mp (.all_elim _ a) (.peano peanoAddS (by simp [PeanoAxioms]))
  have q:HilbertPA (.all (.eq (.add (liftT a) (.succ (.var 0))) (.succ (.add (liftT a) (.var 0))))):=by
    simpa [body,instAny,substF,substT,under,instMap] using p
  have r:=HilbertPA.mp (.all_elim _ b) q
  exact dClosed Γ ⟨by simpa [instAny,substF,substT,instMap,L2733.subst_lift] using r⟩

theorem dSuccInj (Γ:DFormula)(a b:PATerm):
    DProof Γ (.imp (.eq (.succ a) (.succ b)) (.eq a b)):=by
  let body:DFormula:=.all (.imp (.eq (.succ (.var 1)) (.succ (.var 0))) (.eq (.var 1) (.var 0)))
  have p:HilbertPA (instAny body a):=.mp (.all_elim _ a) (.peano peanoInj (by simp [PeanoAxioms]))
  have q:HilbertPA (.all (.imp (.eq (.succ (liftT a)) (.succ (.var 0))) (.eq (liftT a) (.var 0)))):=by
    simpa [body,instAny,substF,substT,under,instMap] using p
  have r:=HilbertPA.mp (.all_elim _ b) q
  exact dClosed Γ ⟨by simpa [instAny,substF,substT,instMap,L2733.subst_lift] using r⟩

theorem dCongAddR {Γ:DFormula}{a b:PATerm}(c:PATerm)(h:DProof Γ (.eq a b)):
    DProof Γ (.eq (.add c a) (.add c b)):=by
  have he:Nonempty (HilbertPA (.imp (.eq a b) (.eq (.add c a) (.add c b)))):=by
    apply congruence_leaf a b _ _ (.eq (liftT (.add c a)) (.add (liftT c) (.var 0))) <;>
      simp [instAny,substF,substT,instMap,L2733.subst_lift]
  exact dMP (dClosed Γ he) h

-- dlt(a,0) is a witnessed impossible equation: a+S d=0.
theorem dNotEx {Γ f:DFormula}(h:DProof (dand (liftFormula Γ) f) botD):
    DProof Γ (.neg (.ex f)):=by
  apply dNotIntro
  apply dExElim (dRight Γ (.ex f))
  have hp:DProof (dand (liftFormula (dand Γ (.ex f))) f) (liftFormula Γ):=
    dWeaken (dLeft (liftFormula Γ) (liftFormula (.ex f)))
      (dLeft (liftFormula (dand Γ (.ex f))) f)
  have hq:=dRight (liftFormula (dand Γ (.ex f))) f
  exact dWeaken h (dAnd hp hq)

theorem dLtZero (Γ:DFormula)(a:PATerm):DProof Γ (.neg (dlt a .zero)):=by
  unfold dlt
  apply dNotEx
  let G:=dand (liftFormula Γ) (.eq (.add (liftT a) (.succ (.var 0))) .zero)
  have he:DProof G (.eq (.add (liftT a) (.succ (.var 0))) .zero):=dRight _ _
  have he':DProof G (.eq (.succ (.add (liftT a) (.var 0))) .zero):=
    dTrans (dSym (dAddSucc G (liftT a) (.var 0))) he
  exact dFalse he' (dNoZero G (.add (liftT a) (.var 0)))

-- Exact first missing bounded schema, WITHOUT semantic completeness.
theorem actual_bound_base (f:DFormula):Nonempty (HilbertPA (dallBelow .zero f)):=by
  apply dTopElim
  unfold dallBelow dexBelow
  apply dNotEx
  let Γ:=dand (liftFormula topD) (dand (dlt (.var 0) (liftT .zero)) (.neg f))
  have hd:DProof Γ (dlt (.var 0) .zero):=dWeaken (dLeft (dlt (.var 0) .zero) (.neg f)) (dRight _ _)
  exact dFalse hd (dLtZero Γ (.var 0))

#print axioms dAddSucc
#print axioms dSuccInj
#print axioms dNotEx
#print axioms dLtZero
#print axioms actual_bound_base
end ATG.PAResearch.L2757
