import EqStandard2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem eq_direct_leaf {c:A.α}(h:EqNewLeafRel A P c):EqProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)

theorem eq_direct {u v w c:A.α}
    (hu:TermGuard A P u)(hv:TermGuard A P v)(hw:TermGuard A P w)(hc:c∈eqLeavesM A u v w):
    EqProvRel A P c:=eq_direct_leaf A P (Or.inr ⟨u,v,w,hu,hv,hw,hc⟩)

theorem eq_refl {u:A.α}(hu:TermGuard A P u):EqProvRel A P (eqCodeM A u u):=
  eq_direct A P hu hu hu (by simp [eqLeavesM])
theorem eq_sym {u v:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)
    (hp:EqProvRel A P (eqCodeM A u v)):EqProvRel A P (eqCodeM A v u):=
  eq_provRel_MP A P (eq_direct A P hu hv hu (by simp [eqLeavesM])) hp
theorem eq_trans {u v w:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)(hw:TermGuard A P w)
    (hp:EqProvRel A P (eqCodeM A u v))(hq:EqProvRel A P (eqCodeM A v w)):
    EqProvRel A P (eqCodeM A u w):=
  eq_provRel_MP A P (eq_provRel_MP A P (eq_direct A P hu hv hw (by simp [eqLeavesM])) hp) hq
theorem eq_succ {u v:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)
    (hp:EqProvRel A P (eqCodeM A u v)):EqProvRel A P (eqCodeM A (succCodeM A u) (succCodeM A v)):=
  eq_provRel_MP A P (eq_direct A P hu hv hu (by simp [eqLeavesM])) hp
theorem eq_addL {u v w:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)(hw:TermGuard A P w)
    (hp:EqProvRel A P (eqCodeM A u v)):EqProvRel A P (eqCodeM A (addCodeM A u w) (addCodeM A v w)):=
  eq_provRel_MP A P (eq_direct A P hu hv hw (by simp [eqLeavesM])) hp
theorem eq_addR {u v w:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)(hw:TermGuard A P w)
    (hp:EqProvRel A P (eqCodeM A u v)):EqProvRel A P (eqCodeM A (addCodeM A w u) (addCodeM A w v)):=
  eq_provRel_MP A P (eq_direct A P hu hv hw (by simp [eqLeavesM])) hp
theorem eq_mulL {u v w:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)(hw:TermGuard A P w)
    (hp:EqProvRel A P (eqCodeM A u v)):EqProvRel A P (eqCodeM A (mulCodeM A u w) (mulCodeM A v w)):=
  eq_provRel_MP A P (eq_direct A P hu hv hw (by simp [eqLeavesM])) hp
theorem eq_mulR {u v w:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v)(hw:TermGuard A P w)
    (hp:EqProvRel A P (eqCodeM A u v)):EqProvRel A P (eqCodeM A (mulCodeM A w u) (mulCodeM A w v)):=
  eq_provRel_MP A P (eq_direct A P hu hv hw (by simp [eqLeavesM])) hp

theorem numRel_same {x u v:A.α}(hu:NumRel A P x u)(hv:NumRel A P x v):u=v:=by
  obtain ⟨z,hz,he⟩:=numRel_total A P x
  exact (he _ hu).trans (he _ hv).symm

-- Literal PA induction in variable y. Env [y,x,u], bind v,w.
noncomputable def addEvalD:DFormula:=.all (.all
  (.imp (numeralAt (.var 2) (.var 1))
    (.imp (numeralAt (.add (.var 3) (.var 2)) (.var 0))
      (eqProvAt (eqCodeT (addCodeT (.var 4) (.var 1)) (.var 0))))))

theorem addEval_model (ρ:A.Env):feval A ρ addEvalD↔
    ∀v w,NumRel A P (ρ 0) v→NumRel A P (A.add (ρ 1) (ρ 0)) w→
      EqProvRel A P (eqCodeM A (addCodeM A (ρ 2) v) w):=by
  change (∀v w,feval A (push w (push v ρ)) (numeralAt (.var 2) (.var 1))→
    feval A (push w (push v ρ)) (numeralAt (.add (.var 3) (.var 2)) (.var 0))→
    feval A (push w (push v ρ)) (eqProvAt (eqCodeT (addCodeT (.var 4) (.var 1)) (.var 0))))↔_
  simp only [numeralAt_model A P,eqProvAt_model A P]
  rfl

theorem internal_add_eval {x y u v w:A.α}(hu:NumRel A P x u)
    (hv:NumRel A P y v)(hw:NumRel A P (A.add x y) w):
    EqProvRel A P (eqCodeM A (addCodeM A u v) w):=by
  let ρ:A.Env:=fun i=>if i=0 then x else u
  have hx (z:A.α):feval A (push z ρ) addEvalD↔
      ∀v w,NumRel A P z v→NumRel A P (A.add x z) w→EqProvRel A P (eqCodeM A (addCodeM A u v) w):=
    addEval_model A P _
  have hb:feval A (push A.zero ρ) addEvalD:=by
    apply (hx _).mpr
    intro v w hv hw
    have hv0:v=zeroCodeM A:=(numRel_zero A P v).mp hv
    rw [(C).add0] at hw
    have hwu:w=u:=numRel_same A P hw hu
    rw [hv0,hwu]
    exact priorProv_embeds A P (internal_add_zero A P x u hu)
  have hs (z:A.α)(hz:feval A (push z ρ) addEvalD):feval A (push (A.succ z) ρ) addEvalD:=by
    apply (hx _).mpr
    intro v w hv hw
    obtain ⟨v0,hv0,hvS⟩:=(numRel_succ A P z v).mp hv
    rw [(C).addS] at hw
    obtain ⟨w0,hw0,hwS⟩:=(numRel_succ A P (A.add x z) w).mp hw
    have hp:EqProvRel A P (eqCodeM A (addCodeM A u v0) w0):=(hx _).mp hz _ _ hv0 hw0
    have gu:=numeral_guard A P hu
    have gv:=numeral_guard A P hv0
    have gw:=numeral_guard A P hw0
    have h1:=priorProv_embeds A P (internal_add_succ A P x z u v0 hu hv0)
    have h2:=eq_succ A P (guard_add A P gu gv) gw hp
    rw [hvS,hwS]
    exact eq_trans A P (guard_add A P gu (guard_succ A P gv))
      (guard_succ A P (guard_add A P gu gv)) (guard_succ A P gw) h1 h2
  exact (hx _).mp (P.2 addEvalD ρ hb hs y) _ _ hv hw

-- Literal PA induction in variable y. Env [y,x,u], bind v,w.
noncomputable def mulEvalD:DFormula:=.all (.all
  (.imp (numeralAt (.var 2) (.var 1))
    (.imp (numeralAt (.mul (.var 3) (.var 2)) (.var 0))
      (eqProvAt (eqCodeT (mulCodeT (.var 4) (.var 1)) (.var 0))))))

theorem mulEval_model (ρ:A.Env):feval A ρ mulEvalD↔
    ∀v w,NumRel A P (ρ 0) v→NumRel A P (A.mul (ρ 1) (ρ 0)) w→
      EqProvRel A P (eqCodeM A (mulCodeM A (ρ 2) v) w):=by
  change (∀v w,feval A (push w (push v ρ)) (numeralAt (.var 2) (.var 1))→
    feval A (push w (push v ρ)) (numeralAt (.mul (.var 3) (.var 2)) (.var 0))→
    feval A (push w (push v ρ)) (eqProvAt (eqCodeT (mulCodeT (.var 4) (.var 1)) (.var 0))))↔_
  simp only [numeralAt_model A P,eqProvAt_model A P]
  rfl

theorem internal_mul_eval {x y u v w:A.α}(hu:NumRel A P x u)
    (hv:NumRel A P y v)(hw:NumRel A P (A.mul x y) w):
    EqProvRel A P (eqCodeM A (mulCodeM A u v) w):=by
  let ρ:A.Env:=fun i=>if i=0 then x else u
  have hx (z:A.α):feval A (push z ρ) mulEvalD↔
      ∀v w,NumRel A P z v→NumRel A P (A.mul x z) w→EqProvRel A P (eqCodeM A (mulCodeM A u v) w):=
    mulEval_model A P _
  have hb:feval A (push A.zero ρ) mulEvalD:=by
    apply (hx _).mpr
    intro v w hv hw
    rw [(numRel_zero A P v).mp hv]
    rw [(C).mul0] at hw
    rw [(numRel_zero A P w).mp hw]
    exact priorProv_embeds A P (direct_arith_prov A P hu hu (by simp [arithCodesM,zeroCodeM]))
  have hs (z:A.α)(hz:feval A (push z ρ) mulEvalD):feval A (push (A.succ z) ρ) mulEvalD:=by
    apply (hx _).mpr
    intro v w hv hw
    obtain ⟨v0,hv0,hvS⟩:=(numRel_succ A P z v).mp hv
    obtain ⟨w0,hw0,_⟩:=numRel_total A P (A.mul x z)
    rw [(C).mulS] at hw
    have hp:EqProvRel A P (eqCodeM A (mulCodeM A u v0) w0):=(hx _).mp hz _ _ hv0 hw0
    have gu:=numeral_guard A P hu
    have gv:=numeral_guard A P hv0
    have gw:=numeral_guard A P hw0
    have gw':=numeral_guard A P hw
    have h1:=priorProv_embeds A P (internal_mul_succ A P x z u v0 hu hv0)
    have h2:=eq_addL A P (guard_mul A P gu gv) gw gu hp
    have h3:=internal_add_eval A P hw0 hu hw
    rw [hvS]
    have hm:=guard_mul A P gu (guard_succ A P gv)
    have hmid:=guard_add A P (guard_mul A P gu gv) gu
    have hmid':=guard_add A P gw gu
    exact eq_trans A P hm hmid gw' h1 (eq_trans A P hmid hmid' gw' h2 h3)
  exact (hx _).mp (P.2 mulEvalD ρ hb hs y) _ _ hv hw

#print axioms eq_direct
#print axioms eq_sym
#print axioms eq_trans
#print axioms eq_succ
#print axioms eq_addL
#print axioms eq_addR
#print axioms eq_mulL
#print axioms eq_mulR
#print axioms internal_add_eval
#print axioms internal_mul_eval
end ATG.PAResearch.L2733
