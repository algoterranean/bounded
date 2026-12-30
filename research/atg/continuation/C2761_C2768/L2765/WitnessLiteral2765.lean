import WitnessSynthesis2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def posExTruthProofD (values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):DFormula:=
  .imp (numeralAt t ct) (.imp (variableGuardD values codes (qfParams f))
    (.imp (dexBelow t (substF (under values) p))
      (witnessProvAt (boundedExT ct (qfCodeT (openCodeMap codes) f)))))
noncomputable def negAllTruthProofD (values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):DFormula:=
  .imp (numeralAt t ct) (.imp (variableGuardD values codes (qfParams f))
    (.imp (.neg (dallBelow t (substF (under values) p)))
      (witnessProvAt (negT (boundedAllT ct (qfCodeT (openCodeMap codes) f))))))

variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem complete_qf_params (ρ:A.Env)(values codes:TS){p:DFormula}(f:QF p)
    (h:∀i∈qfParams f,NumRel A P (teval A ρ (values i)) (teval A ρ (codes i))):
    ∃τ:A.Env,(∀i,NumRel A P (teval A ρ (values i)) (τ i))∧
      qfCodeM A (push A.zero (Arithmetic.envT A ρ codes)) f=qfCodeM A (push A.zero τ) f:=by
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (qfParams f) h
  refine ⟨τ,hτ,?_⟩
  apply qfCode_congr A
  intro i hi
  cases i with
  | zero=>rfl
  | succ i=>exact hcon i (List.mem_filterMap.mpr ⟨i+1,hi,rfl⟩)

include P in
theorem pos_ex_truth_to_proof (ρ:A.Env)(values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):
    feval A ρ (posExTruthProofD values codes t ct f):=by
  change feval A ρ (numeralAt t ct)→feval A ρ (variableGuardD values codes (qfParams f))→
    feval A ρ (dexBelow t (substF (under values) p))→
    feval A ρ (witnessProvAt (boundedExT ct (qfCodeT (openCodeMap codes) f)))
  rw [numeralAt_model A P,variableGuard_model A P,pure_dex A P,witnessProvAt_model A P]
  intro ht hparams hex
  obtain ⟨τ,hτ,hc⟩:=complete_qf_params A P ρ values codes f hparams
  let env:=Arithmetic.envT A ρ values
  obtain ⟨x,hx,hp⟩:=hex
  rw [Arithmetic.substF_eval] at hp
  have he:Arithmetic.envT A (push x ρ) (under values)=push x env:=Arithmetic.env_under A ρ values x
  rw [he] at hp
  have hout:teval A ρ (boundedExT ct (qfCodeT (openCodeMap codes) f))=
    boundedExM A (teval A ρ ct) (teval A ρ (qfCodeT (openCodeMap codes) f)):=rfl
  rw [hout,openCode_eval,hc]
  exact bounded_exists_true A P env τ hτ _ _ f ht ⟨x,hx,hp⟩

include P in
theorem neg_all_truth_to_proof (ρ:A.Env)(values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):
    feval A ρ (negAllTruthProofD values codes t ct f):=by
  change feval A ρ (numeralAt t ct)→feval A ρ (variableGuardD values codes (qfParams f))→
    ¬feval A ρ (dallBelow t (substF (under values) p))→
    feval A ρ (witnessProvAt (negT (boundedAllT ct (qfCodeT (openCodeMap codes) f))))
  rw [numeralAt_model A P,variableGuard_model A P,pure_dall A P,witnessProvAt_model A P,negT_eval,boundedAll_eval,openCode_eval]
  intro ht hparams hnone
  obtain ⟨τ,hτ,hc⟩:=complete_qf_params A P ρ values codes f hparams
  let env:=Arithmetic.envT A ρ values
  have hfalse:¬∀i,ltP A i (teval A ρ t)→feval A (push i env) p:=by
    intro hall
    apply hnone
    intro i hi
    rw [Arithmetic.substF_eval]
    have he:Arithmetic.envT A (push i ρ) (under values)=push i env:=Arithmetic.env_under A ρ values i
    rw [he]
    exact hall i hi
  rw [hc]
  exact bounded_all_false A P env τ hτ _ _ f ht hfalse

#print axioms pos_ex_truth_to_proof
#print axioms neg_all_truth_to_proof
end ATG.PAResearch.L2765
