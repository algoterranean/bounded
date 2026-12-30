import TraceStandard2717
import NumeralAbs2653
namespace ATG.PAResearch.L2717
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open ATG.PAResearch.L2653 ATG.PAResearch.L2693 ATG.PAResearch.L2709
open Arithmetic (feval teval)
set_option maxHeartbeats 2000000

noncomputable def traceProvOf (f:DFormula):DFormula:=provAt (PATerm.numeral (gnumDF f))
noncomputable def traceProvOf_sigma (f:DFormula):Sigma (traceProvOf f):=provAtSigma _

theorem traceProvOf_standard (ρ:Nat→Nat)(f:DFormula):
    feval StandardNat ρ (traceProvOf f)↔Nonempty (HilbertPA f):=by
  rw [traceProvOf,provAt_model StandardNat StandardNat_PA,numeralM_eval]
  have hn (n:Nat):numM StandardNat n=n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>exact congrArg Nat.succ ih
  rw [hn]
  exact standard_trace_hilbert_iff f

theorem trace_H1_semantic (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env){f:DFormula}
    (p:HilbertPA f):feval A ρ (traceProvOf f):=by
  have h:=sigma_standard_upward A P (traceProvOf_sigma f) (fun _=>0)
    ((traceProvOf_standard _ f).mpr ⟨p⟩)
  rw [traceProvOf,provAt_model A P,numeralM_eval] at h ⊢
  exact h

theorem numM_embed (A:Arithmetic)(n:Nat):numM A n=standardEmbed A n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg A.succ ih

theorem pairM_embed (A:Arithmetic.{0})(P:ModelsPA A)(x y:Nat):
    pairM A (standardEmbed A x) (standardEmbed A y)=standardEmbed A (PNP.Meta.PA.pair x y):=by
  unfold pairM PNP.Meta.PA.pair
  rw [embed_add A P]
  change A.add (A.mul (standardEmbed A (x+y+1)) (standardEmbed A (x+y+1))) (standardEmbed A y)=_
  rw [embed_mul A P,embed_add A P]

theorem impM_num (A:Arithmetic.{0})(P:ModelsPA A)(x y:Nat):
    impM A (numM A x) (numM A y)=numM A (5*PNP.Meta.PA.pair x y+1):=by
  unfold impM
  simp only [numM_embed]
  rw [pairM_embed A P,embed_mul A P]
  rfl

-- Literal HBL2 formula at any two fixed standard object formulas:
-- the trace witnesses are still arbitrary internal/nonstandard.
theorem trace_H2_fixed (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(f g:DFormula):
    feval A ρ (.imp (traceProvOf (.imp f g)) (.imp (traceProvOf f) (traceProvOf g))):=by
  change feval A ρ (traceProvOf (.imp f g))→feval A ρ (traceProvOf f)→feval A ρ (traceProvOf g)
  simp only [traceProvOf,provAt_model A P,numeralM_eval]
  rw [show gnumDF (.imp f g)=5*PNP.Meta.PA.pair (gnumDF f) (gnumDF g)+1 from rfl,←impM_num A P]
  exact provRel_MP A P

noncomputable def ConTrace:DFormula:=.neg (traceProvOf contradictionFormula)
theorem ConTrace_standard (ρ:Nat→Nat):feval StandardNat ρ ConTrace:=by
  change ¬feval StandardNat ρ (traceProvOf contradictionFormula)
  rw [traceProvOf_standard]
  rintro ⟨p⟩
  obtain ⟨q⟩:=hilbert_embeds p
  have h:=paProofPlus_sound StandardNat StandardNat_PA q (fun _=>(0:Nat))
  exact Nat.succ_ne_zero 0 h

#print axioms traceProvOf_standard
#print axioms trace_H1_semantic
#print axioms trace_H2_fixed
#print axioms ConTrace_standard
end ATG.PAResearch.L2717
