import FiniteRestore3346
namespace ATG.PAResearch.L3346
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- At fixed exterior rank width B, destination equality has precisely
-- B bit obligations, not an arbitrary-model search.
include P in
theorem finiteDest3346(q e W r z:A.α)(B:Nat)
    (hz:leP A z (A.succ q))
    (hBits:∀j:Nat,j<B→((M).bit (A.add (codeRowI M q (num M B) r) (num M j)) e↔
      rankBit3229 A P W (num M B) z (num M j))):
    destRel3229 A P q (num M B) e W r z:=by
  refine ⟨hz,?_⟩
  intro j hj
  obtain ⟨k,hk,he⟩:=finiteIndex2973 A P j B (lt_le A _ _ hj)
  have hne:k≠B:=fun he' => ((strictPA3085 A P _ _).mpr hj).2 (he.trans (congrArg (num M) he'))
  subst j
  exact hBits k (Nat.lt_of_le_of_ne hk hne)
#print axioms finiteDest3346
end ATG.PAResearch.L3346
