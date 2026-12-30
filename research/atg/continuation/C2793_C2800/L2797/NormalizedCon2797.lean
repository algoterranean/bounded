import NormalizedLaws2797
import NestedLiteral2773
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
theorem normHBL2_fixed (ρ:A.Env)(f g:DFormula):
    feval A ρ (.imp (normOf2797 (.imp f g)) (.imp (normOf2797 f) (normOf2797 g))):=by
  change feval A ρ (normOf2797 (.imp f g))→feval A ρ (normOf2797 f)→feval A ρ (normOf2797 g)
  simp only [normOf2797,normAt_model A P,numeralM_eval]
  rw [show gnumDF (.imp f g)=5*PNP.Meta.PA.pair (gnumDF f) (gnumDF g)+1 from rfl,←impM_num A P]
  exact order_provRel_MP A P

noncomputable def normCon2797:DFormula:=.neg (normOf2797 contradictionFormula)

theorem normCon_standard (ρ:Nat→Nat):feval StandardNat ρ normCon2797:=by
  change ¬feval StandardNat ρ (normOf2797 contradictionFormula)
  rw [normOf_standard]
  rintro ⟨p⟩
  obtain ⟨q⟩:=hilbert_embeds p
  have h:=paProofPlus_sound StandardNat StandardNat_PA q (fun _=>(0:Nat))
  exact Nat.succ_ne_zero 0 h


theorem normCon_not_refutable:¬Nonempty (HilbertPA (.neg normCon2797)):=by
  rintro ⟨p⟩
  obtain ⟨q⟩:=hilbert_embeds p
  exact (paProofPlus_sound StandardNat StandardNat_PA q (fun _=>(0:Nat)))
    (normCon_standard (fun _=>0))
#print axioms normHBL2_fixed
#print axioms normCon_standard
#print axioms normCon_not_refutable
end ATG.PAResearch.L2781
