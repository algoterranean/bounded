import BoundSound2749
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def qfParams {p:DFormula}(f:QF p):List Nat:=(qfVars f).filterMap (fun i=>match i with | 0=>none | j+1=>some j)
def openCodeMap (codes:TS):TS
  | 0=>.zero
  | i+1=>codes i

-- Literal all-model truth-to-proof assertion for actual historical
-- dallBelow, not the alternative prenex ∀ formulation. One QF body,
-- finitely many actual parameter-code guards, and arbitrary internal bound.
noncomputable def boundTruthProofD (values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):DFormula:=
  .imp (numeralAt t ct)
    (.imp (variableGuardD values codes (qfParams f))
      (.imp (dallBelow t (substF (under values) p))
        (boundProvAt (boundedAllT ct (qfCodeT (openCodeMap codes) f)))))

variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem openCode_eval (ρ:A.Env)(codes:TS){p:DFormula}(f:QF p):
    teval A ρ (qfCodeT (openCodeMap codes) f)=qfCodeM A (push A.zero (Arithmetic.envT A ρ codes)) f:=by
  rw [qfCode_eval]
  congr 1
  funext i;cases i <;> rfl

include P in
theorem bound_truth_to_proof (ρ:A.Env)(values codes:TS)(t ct:PATerm){p:DFormula}(f:QF p):
    feval A ρ (boundTruthProofD values codes t ct f):=by
  change feval A ρ (numeralAt t ct)→feval A ρ (variableGuardD values codes (qfParams f))→
    feval A ρ (dallBelow t (substF (under values) p))→
    feval A ρ (boundProvAt (boundedAllT ct (qfCodeT (openCodeMap codes) f)))
  rw [numeralAt_model A P,variableGuard_model A P,pure_dall A P,boundProvAt_model A P,
    boundedAll_eval,openCode_eval]
  intro ht hparams hall
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (qfParams f) hparams
  have hc:qfCodeM A (push A.zero σ) f=qfCodeM A (push A.zero τ) f:=by
    apply qfCode_congr A
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>
      exact hcon i (List.mem_filterMap.mpr ⟨i+1,hi,rfl⟩)
  have htrue:∀i,ltP A i (teval A ρ t)→feval A (push i env) p:=by
    intro i hi
    have hp:=hall i hi
    rw [Arithmetic.substF_eval] at hp
    have he:Arithmetic.envT A (push i ρ) (under values)=push i env:=Arithmetic.env_under A ρ values i
    rwa [he] at hp
  change BoundProvRel A P (boundedAllM A (teval A ρ ct) (qfCodeM A (push A.zero σ) f))
  rw [hc]
  exact qf_bounded_all_true A P env τ hτ _ _ f ht htrue

#print axioms openCode_eval
#print axioms bound_truth_to_proof
end ATG.PAResearch.L2749
