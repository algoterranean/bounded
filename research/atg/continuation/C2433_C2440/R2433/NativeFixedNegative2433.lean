import NativeOldTruth2425
import PaperIOrdinaryVerifier
import GuardedSubpowerRational
import PaperIIIInterpreterGrant
import TV0ActualMod

/-! Actual conventional terminal sentence nonproof in the entire
fixed-interpreter resource family and the characteristic-anchored base,
by the previously archived mixed-characteristic model. No standard PneqNP
or assumed model/negative-witness premise. This isolates the negative half
of I1 before the larger single-interpreter/fixed-family bridge rebuilds. -/
namespace PaperI.Seven.NativeFixedNegative2433
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.MonotoneTV0
open ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.GuardedResourcePrograms
open ATGPaperIIIGenericScanGrant ATGPaperIIINativeOnly
open ATGPaperIIIV0Arith ATGPaperIIINativeCeiling
open PaperI.Native PaperI.NativeFormula PaperI.AdviceTheory PaperI.OrdinaryVerifier
open PaperI.Seven.NativeOldTruth2425
noncomputable section

/-- This is definitionally the previously printed characteristic-anchored
base predicate. The archived name itself awaits its larger dependency. -/
def FixedPrimeBase (p : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ TrueOldBoundedAxiom z ∨ ∃ e : Nat, z = nativeOnly (p^(e+1))

/-- Fixed positive proper rational prefix grants over every separately
fixed legal search code, without the single-interpreter family bridge. -/
def FixedProperUnion (p : Nat) (z : FullFormula) : Prop :=
  FixedPrimeBase p z ∨
    ∃ a d E C, 0<a ∧ a<d ∧ parseMarked .search E = some C ∧ z = literalGrant a d E C

theorem fixed_base_in_subpower (p : Nat) (z : FullFormula)
    (hz : FixedPrimeBase p z) : theory p subpowerGuards z := by
  rcases hz with hv | ⟨phi,rfl,hphi⟩ | ⟨e,rfl⟩
  · exact Or.inl hv
  · refine Or.inr (Or.inl ⟨phi,rfl,?_⟩)
    intro n s
    exact (std_absoluteness phi n s).mpr (hphi _ _)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e,rfl⟩)))

theorem fixed_union_in_subpower (p : Nat) (z : FullFormula)
    (hz : FixedProperUnion p z) : theory p subpowerGuards z := by
  rcases hz with hb | ⟨a,d,E,C,ha,had,hE,rfl⟩
  · exact fixed_base_in_subpower p z hb
  · exact full_source_contains_rational_grant p a d had E C hE

/-- Genuine same-source negative model: all fixed proper grants, all
    separately fixed prime powers, all old true bounded matrices, and
    failure of the exact conventional terminal sentence at every env. -/
theorem actual_fixed_union_negative_model (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ∃ G : AdviceSeed, G.m = p ∧
      Satisfies (hull G) (FixedProperUnion p) ∧
      ∀ n s, ¬Holds (hull G) n s OrdinaryTDecFormula := by
  obtain ⟨G,hG,hT,_,hno⟩ := ordinary_actual_full_subpower_countermodel p q hpq
  exact ⟨G,hG,fun z hz => hT z (fixed_union_in_subpower p z hz),hno⟩

theorem actual_fixed_union_nonproof (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬Provable (FixedProperUnion p) OrdinaryTDecFormula := by
  obtain ⟨G,_,hG,hn⟩ := actual_fixed_union_negative_model p q hpq
  let n : NEnv (hull G) := fun _ => (hull G).zero
  let s : SEnv (hull G) := fun _ => defaultStr G
  exact countermodel_nonproof _ hG n s (hn n s)

theorem fixed_prime_base_nonproof (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬Provable (FixedPrimeBase p) OrdinaryTDecFormula :=
  fun d => actual_fixed_union_nonproof p q hpq
    (derives_mono (fun _ hz => Or.inl hz) d)

/-- No external distinct-prime assumption is needed for any given p. -/
theorem fixed_union_any_prime_nonproof (p : Nat) [Fact p.Prime] :
    ¬Provable (FixedProperUnion p) OrdinaryTDecFormula := by
  by_cases h : p=2
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact actual_fixed_union_nonproof p 3 (by omega)
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact actual_fixed_union_nonproof p 2 h

/-- Every actual model of TV0 plus the same true old bounded axioms
    satisfies the whole primed base. Neither compiler nor Henkin
    completeness is needed for this semantic transfer. -/
theorem augmented_TV0_models_fixed_base (p : Nat) (hp : 0<p) (M : Model)
    (H : Satisfies M (OldTruthExtension TV0Axiom)) :
    Satisfies M (FixedPrimeBase p) := by
  have HTV : Satisfies M TV0Axiom := fun f hf => H f (Or.inl hf)
  intro z hz n s
  rcases hz with hv | ht | ⟨e,rfl⟩
  · exact HTV _ (Or.inl hv) n s
  · exact H _ (Or.inr ht) n s
  · have HV : Satisfies M V0.Axiom := fun f hf => HTV f (Or.inl hf)
    exact TV0_satisfies_nativeOnly (basic_facts M HV s) HV s M HTV (p^(e+1)) (pow_pos hp _) n s

/-- Actual model transfer for the full fixed-code union, not just the base. -/
theorem augmented_TV0_models_fixed_union (p : Nat) (hp : 0<p) (M : Model)
    (H : Satisfies M (OldTruthExtension TV0Axiom)) :
    Satisfies M (FixedProperUnion p) := by
  have HTV : Satisfies M TV0Axiom := fun f hf => H f (Or.inl hf)
  have HV : Satisfies M V0.Axiom := fun f hf => HTV f (Or.inl hf)
  intro z hz n s
  rcases hz with hb | ⟨a,d,E,C,ha,had,hE,rfl⟩
  · exact augmented_TV0_models_fixed_base p hp M H z hb n s
  · exact TV0_native_fixed_grant M HV HTV a d E C hE n s

#print axioms augmented_TV0_models_fixed_union
#print axioms fixed_base_in_subpower
#print axioms fixed_union_in_subpower
#print axioms actual_fixed_union_negative_model
#print axioms actual_fixed_union_nonproof
#print axioms fixed_prime_base_nonproof
#print axioms fixed_union_any_prime_nonproof
#print axioms augmented_TV0_models_fixed_base
end
end PaperI.Seven.NativeFixedNegative2433
