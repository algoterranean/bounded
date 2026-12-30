import NumericChecker2677
namespace ATG.PAResearch.L2677
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669
open Arithmetic (feval)
def absurdSentence : DFormula:=.eq (.succ .zero) .zero

theorem numeric_proof_valid (A:Arithmetic) (P:ModelsPA A) (f:DFormula) (p:Nat)
    (hp:numericProof p (gnumDF f)=true) (ρ:A.Env):feval A ρ f:=by
  obtain ⟨d⟩:=(numericProof_iff f).mp ⟨p,hp⟩
  exact paProof_sound A P d ρ

theorem no_numeric_proof_of_false (A:Arithmetic) (P:ModelsPA A) :
    ∀ p, numericProof p (gnumDF absurdSentence)=false:=by
  intro p
  cases hp:numericProof p (gnumDF absurdSentence) with
  | false=>rfl
  | true=>
    exfalso
    have h:=numeric_proof_valid A P absurdSentence p hp (fun _=>A.zero)
    exact (core_of_literal_PA A P).noZero A.zero h

-- This is external soundness at ordinary natural-number proof codes only;
-- it does not assert that PA satisfies its own internal consistency sentence.
#print axioms numeric_proof_valid
#print axioms no_numeric_proof_of_false
end ATG.PAResearch.L2677
