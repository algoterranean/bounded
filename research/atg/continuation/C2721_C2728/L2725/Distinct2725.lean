import DirectProv2725
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

-- Uniform arithmetic disequality: for two arbitrary internal numeral
-- codes with y<x, produce an actual internal proof of ¬(num x=num y).
-- The PA induction formula quantifies the actual code witnesses.
noncomputable def orderedNeqD:DFormula:=.all (.all (.all
  (.imp (dlt (.var 2) (.var 3))
    (.imp (numeralAt (.var 3) (.var 1))
      (.imp (numeralAt (.var 2) (.var 0))
        (newProvAt (negT (eqCodeT (.var 1) (.var 0)))))))))

theorem orderedNeqD_model (ρ:A.Env):feval A ρ orderedNeqD↔
    ∀y u v,ltP A y (ρ 0)→NumRel A P (ρ 0) u→NumRel A P y v→
      NewProvRel A P (negM A (eqCodeM A u v)):=by
  change (∀y u v,feval A (push v (push u (push y ρ))) (.imp _ (.imp _ (.imp _ _))))↔_
  change (∀y u v,feval A (push v (push u (push y ρ))) (dlt (.var 2) (.var 3))→
    feval A (push v (push u (push y ρ))) (numeralAt (.var 3) (.var 1))→
    feval A (push v (push u (push y ρ))) (numeralAt (.var 2) (.var 0))→
    feval A (push v (push u (push y ρ))) (newProvAt (negT (eqCodeT (.var 1) (.var 0)))))↔_
  simp only [dlt_eval_pure,numeralAt_model A P,newProvAt_model A P,negT_eval,eqCode_eval]
  rfl

theorem internal_ordered_neq (x y u v:A.α)(hxy:ltP A y x)
    (hu:NumRel A P x u)(hv:NumRel A P y v):
    NewProvRel A P (negM A (eqCodeM A u v)):=by
  let ρ:A.Env:=fun _=>A.zero
  have hx (z:A.α):feval A (push z ρ) orderedNeqD↔
      ∀y u v,ltP A y z→NumRel A P z u→NumRel A P y v→NewProvRel A P (negM A (eqCodeM A u v)):=
    orderedNeqD_model A P _
  have hb:feval A (push A.zero ρ) orderedNeqD:=(hx _).mpr
    (fun y _ _ h _ _=>False.elim (not_lt_zero A C y h))
  have hs (z:A.α)(hz:feval A (push z ρ) orderedNeqD):
      feval A (push (A.succ z) ρ) orderedNeqD:=by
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
      have hi:=internal_succ_injective A P z j w t hw ht
      have hcon:=new_provRel_Contra A P hi
      rw [hwu,htv]
      exact new_provRel_MP A P hcon hprev
  exact (hx _).mp (P.2 orderedNeqD ρ hb hs x) y u v hxy hu hv

-- Literal formula evaluated on arbitrary model environments.
include P in
theorem ordered_neq_semantic (ρ:A.Env):feval A ρ orderedNeqD:=
  (orderedNeqD_model A P _).mpr (fun y u v h hu hv=>internal_ordered_neq A P _ _ _ _ h hu hv)

#print axioms orderedNeqD_model
#print axioms internal_ordered_neq
#print axioms ordered_neq_semantic
end ATG.PAResearch.L2725
