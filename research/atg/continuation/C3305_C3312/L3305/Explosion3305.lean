import FixedCodeProof3293
namespace ATG.PAResearch.L3305
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2709
open Arithmetic (feval)
set_option maxHeartbeats 3000000
attribute [local irreducible] normOf2797
theorem normalizedExplosion3305(hc:HilbertComplete2805)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(f:DFormula)
    (hp:feval A ρ (normOf2797 ATG.PAResearch.L2693.contradictionFormula)):
    feval A ρ (normOf2797 f):=by
  obtain ⟨q⟩:=hc (.imp ATG.PAResearch.L2693.contradictionFormula f) (by
    intro B Q σ h
    change B.succ B.zero=B.zero at h
    exact False.elim ((core_of_literal_PA B Q).noZero _ h))
  exact normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ q) hp
#print axioms normalizedExplosion3305
end ATG.PAResearch.L3305
