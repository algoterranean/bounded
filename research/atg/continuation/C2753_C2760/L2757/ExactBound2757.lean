import BinderAlgebra2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2589
set_option maxHeartbeats 3000000

theorem actual_bounded_schemas:BoundedSchemaHilbert:=⟨actual_bound_base,fun f t _=>actual_bound_step f t⟩

-- Both directions now unconditional: actual old corrected Hilbert and
-- numeric checker versus L2749 bounded proof synthesis trace.
theorem bound_hilbert_exact (f:DFormula):
    BoundProvRel StandardNat StandardNat_PA (gnumDF f)↔Nonempty (HilbertPA f):=
  bound_standard_trace_hilbert_iff actual_bounded_schemas f
theorem bound_numeric_exact (f:DFormula):
    BoundProvRel StandardNat StandardNat_PA (gnumDF f)↔
      ∃p,L2701.numericProofPlus p (gnumDF f)=true:=
  bound_standard_trace_numeric_iff actual_bounded_schemas f

-- Actual derived duality needed to transport the positive bounded
-- universal proof for negated body to a negative bounded existential.
theorem actual_bounded_dual (f:DFormula)(t:PATerm):
    Nonempty (HilbertPA (.imp (dallBelow t (.neg f)) (.neg (dexBelow t f)))):=by
  change DProof (dallBelow t (.neg f)) (.neg (dexBelow t f))
  unfold dexBelow at ⊢
  change DProof (dallBelow t (.neg f)) (.neg (.ex (dand (dlt (.var 0) (liftT t)) f)))
  apply dNotEx
  let Γ:=dallBelow t (.neg f)
  let G:=dand (liftFormula Γ) (dand (dlt (.var 0) (liftT t)) f)
  have hΓ:DProof G (liftFormula Γ):=dLeft _ _
  have hlt:DProof G (dlt (.var 0) (liftT t)):=dWeaken (dLeft _ _) (dRight _ _)
  have hf:DProof G f:=dWeaken (dRight _ _) (dRight _ _)
  have hn:DProof G (.neg f):=dWeaken (boundUse (.neg f) t) (dAnd hΓ hlt)
  exact dFalse hf hn

#print axioms actual_bounded_schemas
#print axioms bound_hilbert_exact
#print axioms bound_numeric_exact
#print axioms actual_bounded_dual
end ATG.PAResearch.L2757
