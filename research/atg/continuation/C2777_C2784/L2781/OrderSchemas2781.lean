import TermLiteral2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733
open ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
set_option maxHeartbeats 3000000

theorem lift_dle (a b:PATerm):liftFormula (dle a b)=dle (liftT a) (liftT b):=by
  simp only [liftFormula,dle,substF,substT,under,L2621.subst_lift,subst_raise]

theorem actual_le_ltSucc (a t:PATerm):Nonempty (HilbertPA (.imp (dle a t) (dlt a (.succ t)))):=by
  change DProof (dle a t) (dlt a (.succ t))
  let f:DFormula:=.eq (.add (liftT a) (.var 0)) (liftT t)
  change DProof (.ex f) (dlt a (.succ t))
  apply dExElim (dHyp _)
  let Γ:=dand (liftFormula (.ex f)) f
  have h:DProof Γ (.eq (.add (liftT a) (.var 0)) (liftT t)):=dRight _ _
  have hs:DProof Γ (.eq (.succ (.add (liftT a) (.var 0))) (.succ (liftT t))):=by
    let g:DFormula:=.eq (.succ (.add (liftT (liftT a)) (.var 1))) (.succ (.var 0))
    have hg:DProof Γ (.imp (.eq (.add (liftT a) (.var 0)) (liftT t))
      (.imp (.eq (.succ (.add (liftT a) (.var 0))) (.succ (.add (liftT a) (.var 0))))
      (.eq (.succ (.add (liftT a) (.var 0))) (.succ (liftT t))))) :=
      dClosed Γ ⟨by simpa [g,instAny,instMap,substF,substT,L2733.subst_lift] using
        (HilbertPA.eq_sub g (.add (liftT a) (.var 0)) (liftT t))⟩
    exact dMP (dMP hg h) (dRefl _ _)
  have hnew:=dTrans (dAddSucc Γ (liftT a) (.var 0)) hs
  rw [lift_dlt]
  let g:DFormula:=.eq (.add (liftT (liftT a)) (.succ (.var 0))) (.succ (liftT (liftT t)))
  have he:DProof Γ (instAny g (.var 0)):=by
    simpa [g,instAny,instMap,substF,substT,L2733.subst_lift] using hnew
  exact dExIntro he

theorem actual_ltSucc_le (a t:PATerm):Nonempty (HilbertPA (.imp (dlt a (.succ t)) (dle a t))) :=by
  change DProof (dlt a (.succ t)) (dle a t)
  let f:DFormula:=.eq (.add (liftT a) (.succ (.var 0))) (.succ (liftT t))
  change DProof (.ex f) (dle a t)
  apply dExElim (dHyp _)
  let Γ:=dand (liftFormula (.ex f)) f
  have h:DProof Γ (.eq (.add (liftT a) (.succ (.var 0))) (.succ (liftT t))):=dRight _ _
  have h':DProof Γ (.eq (.succ (.add (liftT a) (.var 0))) (.succ (liftT t))):=
    dTrans (dSym (dAddSucc Γ (liftT a) (.var 0))) h
  have he:=dMP (dSuccInj Γ (.add (liftT a) (.var 0)) (liftT t)) h'
  rw [lift_dle]
  let g:DFormula:=.eq (.add (liftT (liftT a)) (.var 0)) (liftT (liftT t))
  have he':DProof Γ (instAny g (.var 0)):=by
    simpa [g,instAny,instMap,substF,substT,L2733.subst_lift] using he
  exact dExIntro he'

#print axioms actual_le_ltSucc
#print axioms actual_ltSucc_le
end ATG.PAResearch.L2781
