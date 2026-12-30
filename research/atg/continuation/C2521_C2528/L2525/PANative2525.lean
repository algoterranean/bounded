import PABetaFinal2525
import NamedNativePA2517
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier
open Arithmetic (feval)
variable (A : Arithmetic)

-- Derived canonical numeric-string model on the actual PA carrier.
-- Every operation and code exists from the six literal Peano axioms
-- and actual first-order induction; no external arithmetic/β hypothesis.
noncomputable def actual_PA_words (P:ModelsPA A) : Model :=
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  wordModel E (expanded_half A C)
    (actualWordGraphs E (expanded_base A C) (expanded_beta A C)
      (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C))

theorem actual_all_fullFormula_PA_model (P:ModelsPA A)
    (p:FullFormula) (ρ:A.Env) :
    feval A ρ (arithSentence p)↔
      Holds (actual_PA_words A P) (fun _=>A.zero) (fun _=>A.zero) p := by
  let C:=core_of_literal_PA A P
  exact (feval_expanded A C ρ (arithSentence p)).symm.trans
    (arithSentence_model (expanded A C) (expanded_base A C) (expanded_beta A C)
      (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C) p ρ)

-- Exact historical ordinary terminal-computation formula, not a new
-- proxy SAT sentence. Pure PA syntax under the genuine PA model axioms.
theorem actual_named_PA_model (P:ModelsPA A) (ρ:A.Env) :
    feval A ρ PA_TDec ↔
      Holds (actual_PA_words A P) (fun _=>A.zero) (fun _=>A.zero) OrdinaryTDecFormula := by
  exact actual_all_fullFormula_PA_model A P OrdinaryTDecFormula ρ

#print axioms actual_all_fullFormula_PA_model
#print axioms actual_named_PA_model
end ATG.PAResearch.L2525
