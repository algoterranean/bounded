import V0Comp3205
import V0Basic3205
import PaperIActualDecisionSyntax
import PaperIPrefixVerifier
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.PrefixVerifier PaperI.PrefixReverse
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
include P in
theorem literalPAV03205:Satisfies M V0.Axiom:=
  V0.satisfies_base M (actualV0Basic3205 A P) (actualV0Comp3205 A P)

include P in
theorem actualGrammar3205(F:A.α):
    Eval M (fun _=>A.zero) (fun _=>F) rawValidCNFFormula↔RawValidI M F:=
  rawValidCNFFormula_semI M (literalPAV03205 A P) _ _

#print axioms literalPAV03205
#print axioms actualGrammar3205
end ATG.PAResearch.L3205
