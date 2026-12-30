import CodeTransport2797
import NormalizedCon2797
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2653 ATG.PAResearch.L2645
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)

include P in
theorem normHBL3_fixed (ρ:A.Env)(f:DFormula):
    feval A ρ (.imp (normOf2797 f) (normOf2797 (normOf2797 f))):=by
  change feval A ρ (normOf2797 f)→feval A ρ (normOf2797 (normOf2797 f))
  intro h
  have hz : OrderProvRel A P (standardEmbed A (gnumDF f)) := by
    have hp := (normAt_model A P ρ (PATerm.numeral (gnumDF f))).mp h
    rw [numeralM_eval,numM_embed] at hp
    exact hp
  have he := (normProv_model A P _).mp (normHBL3_semantic A P (numRel_embed_code A P (gnumDF f)) hz)
  have hcode := normCode_embed A P (gnumDF f)
  have hx : OrderProvRel A P (standardEmbed A (gnumDF (normAt2797 (PATerm.numeral (gnumDF f))))) :=
    hcode ▸ he
  have hh : OrderProvRel A P (teval A ρ (PATerm.numeral (gnumDF (normOf2797 f)))) := by
    rw [numeralM_eval,numM_embed]
    exact hx
  exact (normAt_model A P ρ _).mpr hh
#print axioms normHBL3_fixed
end ATG.PAResearch.L2781
