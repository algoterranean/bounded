import DualSynthesis2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def negExTruthProofD (values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):DFormula:=
  .imp (numeralAt t ct) (.imp (variableGuardD values codes (qfParams f))
    (.imp (.neg (dexBelow t (substF (under values) p)))
      (dualProvAt (boundedNegExT ct (qfCodeT (openCodeMap codes) f)))))

variable (A:Arithmetic.{0})(P:ModelsPA A)
include P in
theorem neg_ex_truth_to_proof (ρ:A.Env)(values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):
    feval A ρ (negExTruthProofD values codes t ct f):=by
  change feval A ρ (numeralAt t ct)→feval A ρ (variableGuardD values codes (qfParams f))→
    ¬feval A ρ (dexBelow t (substF (under values) p))→
    feval A ρ (dualProvAt (boundedNegExT ct (qfCodeT (openCodeMap codes) f)))
  rw [numeralAt_model A P,variableGuard_model A P,pure_dex A P,dualProvAt_model A P]
  intro ht hparams hnone
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (qfParams f) hparams
  have hc:qfCodeM A (push A.zero σ) f=qfCodeM A (push A.zero τ) f:=by
    apply qfCode_congr A
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>exact hcon i (List.mem_filterMap.mpr ⟨i+1,hi,rfl⟩)
  have hfalse:∀i,ltP A i (teval A ρ t)→¬feval A (push i env) p:=by
    intro i hi hp
    apply hnone
    refine ⟨i,hi,?_⟩
    rw [Arithmetic.substF_eval]
    have he:Arithmetic.envT A (push i ρ) (under values)=push i env:=Arithmetic.env_under A ρ values i
    rwa [he]
  have he:teval A ρ (boundedNegExT ct (qfCodeT (openCodeMap codes) f))=
      boundedNegExM A (teval A ρ ct) (teval A ρ (qfCodeT (openCodeMap codes) f)):=rfl
  rw [he,openCode_eval,hc]
  exact bounded_neg_ex_synthesis A P env τ hτ _ _ f ht hfalse

#print axioms neg_ex_truth_to_proof
end ATG.PAResearch.L2757
