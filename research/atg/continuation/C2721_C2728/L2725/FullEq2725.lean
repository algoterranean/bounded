import Distinct2725
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

-- Uniform arithmetic disequality: for two arbitrary internal numeral
-- codes with y<x, produce an actual internal proof of ¬(num y=num x).
-- The PA induction formula quantifies the actual code witnesses.
noncomputable def revNeqD:DFormula:=.all (.all (.all
  (.imp (dlt (.var 2) (.var 3))
    (.imp (numeralAt (.var 3) (.var 1))
      (.imp (numeralAt (.var 2) (.var 0))
        (newProvAt (negT (eqCodeT (.var 0) (.var 1)))))))))

theorem revNeqD_model (ρ:A.Env):feval A ρ revNeqD↔
    ∀y u v,ltP A y (ρ 0)→NumRel A P (ρ 0) u→NumRel A P y v→
      NewProvRel A P (negM A (eqCodeM A v u)):=by
  change (∀y u v,feval A (push v (push u (push y ρ))) (.imp _ (.imp _ (.imp _ _))))↔_
  change (∀y u v,feval A (push v (push u (push y ρ))) (dlt (.var 2) (.var 3))→
    feval A (push v (push u (push y ρ))) (numeralAt (.var 3) (.var 1))→
    feval A (push v (push u (push y ρ))) (numeralAt (.var 2) (.var 0))→
    feval A (push v (push u (push y ρ))) (newProvAt (negT (eqCodeT (.var 0) (.var 1)))))↔_
  simp only [dlt_eval_pure,numeralAt_model A P,newProvAt_model A P,negT_eval,eqCode_eval]
  rfl

theorem internal_reversed_neq (x y u v:A.α)(hxy:ltP A y x)
    (hu:NumRel A P x u)(hv:NumRel A P y v):
    NewProvRel A P (negM A (eqCodeM A v u)):=by
  let ρ:A.Env:=fun _=>A.zero
  have hx (z:A.α):feval A (push z ρ) revNeqD↔
      ∀y u v,ltP A y z→NumRel A P z u→NumRel A P y v→NewProvRel A P (negM A (eqCodeM A v u)):=
    revNeqD_model A P _
  have hb:feval A (push A.zero ρ) revNeqD:=(hx _).mpr
    (fun y _ _ h _ _=>False.elim (not_lt_zero A C y h))
  have hs (z:A.α)(hz:feval A (push z ρ) revNeqD):
      feval A (push (A.succ z) ρ) revNeqD:=by
    apply (hx _).mpr
    intro y u v hlt hnu hnv
    obtain ⟨w,hw,hwu⟩:=(numRel_succ A P z u).mp hnu
    rcases zero_or_succ A C y with rfl|⟨j,rfl⟩
    · have hv0:v=zeroCodeM A:=(numRel_zero A P v).mp hnv
      rw [hwu,hv0]
      exact direct_arith_prov A P hw hw (by simp [arithCodesM])
    · obtain ⟨t,ht,htv⟩:=(numRel_succ A P j v).mp hnv
      have hlt':ltP A j z:=(succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp hlt)
      have hprev:= (hx _).mp hz j w t hlt' hw ht
      have hi:=internal_succ_injective A P j z t w ht hw
      have hcon:=new_provRel_Contra A P hi
      rw [hwu,htv]
      exact new_provRel_MP A P hcon hprev
  exact (hx _).mp (P.2 revNeqD ρ hb hs x) y u v hxy hu hv

-- Literal formula evaluated on arbitrary model environments.
include P in
theorem reversed_neq_semantic (ρ:A.Env):feval A ρ revNeqD:=
  (revNeqD_model A P _).mpr (fun y u v h hu hv=>internal_reversed_neq A P _ _ _ _ h hu hv)

#print axioms revNeqD_model
#print axioms internal_reversed_neq
#print axioms reversed_neq_semantic
-- For arbitrary internal numeral arguments: true equality yields actual
-- proof; false equality yields actual proof of its literal negation.
theorem internal_eq_true {x y u v:A.α}(hx:NumRel A P x u)(hy:NumRel A P y v)
    (he:x=y):NewProvRel A P (eqCodeM A u v):=by
  subst y
  obtain ⟨z,hz,hu⟩:=numRel_total A P x
  have huv:u=v:=(hu u hx).trans (hu v hy).symm
  rw [huv]
  exact internal_numeral_refl A P x v hy

theorem internal_eq_false {x y u v:A.α}(hx:NumRel A P x u)(hy:NumRel A P y v)
    (he:x≠y):NewProvRel A P (negM A (eqCodeM A u v)):=by
  rcases le_total A C x y with h|h
  · have hl:= (le_lt_or_eq A C x y).mp h
    rcases hl with hl|hl
    · exact internal_reversed_neq A P y x v u hl hy hx
    · exact False.elim (he hl)
  · have hl:= (le_lt_or_eq A C y x).mp h
    rcases hl with hl|hl
    · exact internal_ordered_neq A P x y u v hl hx hy
    · exact False.elim (he hl.symm)

-- Pure literal code-relations on arbitrary environments give actual
-- internal proofs of either correct equality verdict.
include P in
theorem internal_equality_semantic (ρ:A.Env)(x y u v:PATerm):
    feval A ρ (.imp (numeralAt x u) (.imp (numeralAt y v)
      (dand (.imp (.eq x y) (newProvAt (eqCodeT u v)))
        (.imp (.neg (.eq x y)) (newProvAt (negT (eqCodeT u v))))))):=by
  change feval A ρ (numeralAt x u)→feval A ρ (numeralAt y v)→feval A ρ (dand _ _)
  rw [numeralAt_model A P,numeralAt_model A P,Arithmetic.dand_eval]
  intro hx hy
  change ((teval A ρ x=teval A ρ y)→feval A ρ (newProvAt (eqCodeT u v))) ∧
    ((teval A ρ x≠teval A ρ y)→feval A ρ (newProvAt (negT (eqCodeT u v))))
  rw [newProvAt_model A P,newProvAt_model A P,eqCode_eval,negT_eval,eqCode_eval]
  exact ⟨internal_eq_true A P hx hy,internal_eq_false A P hx hy⟩

#print axioms internal_eq_true
#print axioms internal_eq_false
#print axioms internal_equality_semantic
end ATG.PAResearch.L2725
