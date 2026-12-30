import Pi1Guard2613
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval)

-- Pure bounded arithmetic syntax in the language 0,S,+,×,= and definable
-- order; ordinary Delta0 formulas using < bounds are represented directly.
-- <= bounded quantifiers are encoded using successor of the bound.
inductive PureBounded : DFormula→Type
  | eq (s t:PATerm):PureBounded (.eq s t)
  | lt (s t:PATerm):PureBounded (dlt s t)
  | le (s t:PATerm):PureBounded (dle s t)
  | neg {f}:PureBounded f→PureBounded (.neg f)
  | imp {f g}:PureBounded f→PureBounded g→PureBounded (.imp f g)
  | and {f g}:PureBounded f→PureBounded g→PureBounded (dand f g)
  | or {f g}:PureBounded f→PureBounded g→PureBounded (dor f g)
  | all (t:PATerm) {f}:PureBounded f→PureBounded (dallBelow t f)
  | ex (t:PATerm) {f}:PureBounded f→PureBounded (dexBelow t f)

def purePaid {f:DFormula}:PureBounded f→Paid f
  | .eq s t=>.eq s t
  | .lt s t=>.lt s t
  | .le s t=>.le s t
  | .neg p=>.neg (purePaid p)
  | .imp p q=>.imp (purePaid p) (purePaid q)
  | .and p q=>.and (purePaid p) (purePaid q)
  | .or p q=>.or (purePaid p) (purePaid q)
  | .all t p=>.all t (purePaid p)
  | .ex t p=>.ex t (purePaid p)

-- The precise standard-true Pi1 family, literally universal closures of
-- pure bounded matrices. We permit extra free slots evaluated at zero,
-- which includes all closed Pi1 sentences and harmless constant-zero
-- instances of formulas with free slots.
def TruePi1Model (M:Arithmetic):Prop :=
  ∀k f,Nonempty (PureBounded f)→
    feval StandardNat (fun _=>(0:Nat)) (allK k f)→
    feval M (fun _=>M.zero) (allK k f)

theorem actual_truePi1_positive (h:PaidEscape):
    ∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec := by
  obtain ⟨M,PM,hg,ρ,hp⟩:=all_paid_universals_positive h
  exact ⟨M,PM,fun k f ⟨pf⟩ hs=>hg k f ⟨purePaid pf⟩ hs,ρ,hp⟩

theorem actual_truePi1_pair (hneg:¬PNP.Complexity.PeqNP) (h:PaidEscape):
    (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧TruePi1Model N∧∃ρ:N.Env,¬feval N ρ PA_TDec) := by
  refine ⟨actual_truePi1_positive h,⟨StandardNat,StandardNat_PA,?_,(fun _=>(0:Nat)),?_⟩⟩
  · exact fun _ _ _ h=>h
  · exact fun hp=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp hp)

#print axioms purePaid
#print axioms actual_truePi1_positive
#print axioms actual_truePi1_pair
end ATG.PAResearch.L2613
