import NormalizedHBL2789
import OrderStandard2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2653 ATG.PAResearch.L2701
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000

variable (A:Arithmetic.{0})(P:ModelsPA A)

noncomputable def normAt2797 (t:PATerm):DFormula:=substF (oneMap t) normProv2789

theorem normAt_model (ρ:A.Env)(t:PATerm):
    feval A ρ (normAt2797 t)↔OrderProvRel A P (teval A ρ t):=by
  rw [normAt2797,Arithmetic.substF_eval,normProv_model A P]
  rfl

def normCodeEnv2797 : TS
  | 0 => .var 0
  | _ => zeroCodeT

noncomputable def normCodeT2797 : PATerm:=formT normCodeEnv2797 0 normProv2789

theorem normCode_eval (ρ:A.Env):
    teval A ρ normCodeT2797 =
    formM A (push (ρ 0) (fun _=>zeroCodeM A)) 0 normProv2789:=by
  rw [normCodeT2797,form_eval]
  congr 1
  funext i
  cases i <;> rfl

noncomputable def normHBL3D2797:DFormula:=.all (.all (.imp (numeralAt (.var 1) (.var 0))
  (.imp (normAt2797 (.var 1)) (normAt2797 normCodeT2797))))

include P in
theorem normHBL3_literal (ρ:A.Env):feval A ρ normHBL3D2797:=by
  intro x s
  change feval A (push s (push x ρ)) (numeralAt (.var 1) (.var 0)) →
    feval A (push s (push x ρ)) (normAt2797 (.var 1)) →
    feval A (push s (push x ρ)) (normAt2797 normCodeT2797)
  simp only [numeralAt_model A P,normAt_model A P,normCode_eval A]
  intro hs hp
  exact (normProv_model A P _).mp (normHBL3_semantic A P hs hp)

noncomputable def normHBL2D2797:DFormula:=.all (.all (.imp (normAt2797 (impT (.var 1) (.var 0)))
  (.imp (normAt2797 (.var 1)) (normAt2797 (.var 0)))))

include P in
theorem normHBL2_literal (ρ:A.Env):feval A ρ normHBL2D2797:=by
  intro f g
  change feval A (push g (push f ρ)) (normAt2797 (impT (.var 1) (.var 0))) →
    feval A (push g (push f ρ)) (normAt2797 (.var 1)) →
    feval A (push g (push f ρ)) (normAt2797 (.var 0))
  rw [normAt_model A P,normAt_model A P,normAt_model A P,impT_eval]
  exact order_provRel_MP A P

noncomputable def normAtSigma2797 (t:PATerm):Sigma (normAt2797 t):=
  sigma_subst _ (sigma_ex (sigma_of_bounded normMatrixBound2789))

noncomputable def normOf2797 (f:DFormula):DFormula:=normAt2797 (PATerm.numeral (gnumDF f))

theorem normOf_standard (ρ:Nat→Nat)(f:DFormula):
    feval StandardNat ρ (normOf2797 f)↔Nonempty (HilbertPA f):=by
  rw [normOf2797,normAt_model StandardNat StandardNat_PA,numeralM_eval,std_numM]
  exact order_standard_trace_hilbert_iff f

theorem normOf_numeric (ρ:Nat→Nat)(f:DFormula):
    feval StandardNat ρ (normOf2797 f)↔∃p,numericProofPlus p (gnumDF f)=true:=by
  rw [normOf2797,normAt_model StandardNat StandardNat_PA,numeralM_eval,std_numM]
  exact order_standard_trace_numeric_iff f

include P in
theorem normHBL1_fixed (ρ:A.Env){f:DFormula}(h:HilbertPA f):feval A ρ (normOf2797 f):=by
  have h' := sigma_standard_upward A P (normAtSigma2797 (PATerm.numeral (gnumDF f))) (fun _=>0)
    ((normOf_standard _ f).mpr ⟨h⟩)
  rw [normOf2797,normAt_model A P,numeralM_eval]
  rw [normAt_model A P,numeralM_eval] at h'
  exact h'

#print axioms normAt_model
#print axioms normCode_eval
#print axioms normHBL3_literal
#print axioms normHBL2_literal
#print axioms normOf_standard
#print axioms normOf_numeric
#print axioms normHBL1_fixed
end ATG.PAResearch.L2781
