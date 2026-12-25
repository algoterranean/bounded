import PaperIIIGraphKonigCountermodel
import PaperIIIGraphKonigStandard
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceSeedModel ATG.GuardedAdviceAppointment ATG.GuardedSquareSeed
open ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceModClosure ATGPaperIIIModTheory
open PaperI.SubpowerAvoidance PaperI.AdviceGrant PaperI.AdviceTheory
open ATG.StandardV0 ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant PaperI.OrdinaryInterpreterTransfer
noncomputable section
set_option maxHeartbeats 2500000

def KonigIndependent (T : Theory) : Prop :=
  ¬Provable T konigFormula∧¬Provable T (.not konigFormula)

theorem actual_konig_every_prime_independent (p : Nat) [Fact p.Prime] :
    KonigIndependent (theory p subpowerGuards) := by
  refine ⟨?_,?_⟩
  · by_cases hp:p=2
    · letI:Fact (Nat.Prime 3):=⟨by decide⟩
      exact konig_nonproof p 3 (by omega)
    · letI:Fact (Nat.Prime 2):=⟨by decide⟩
      exact konig_nonproof p 2 hp
  · let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
    let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ (std_satisfies_theory p (Fact.out:Nat.Prime p).pos subpowerGuards)
      n s (fun h=>h (standard_konig_literal n s))

theorem konig_independent_proof_subset {T U : Theory}
    (hTU : ∀ p,T p→Provable U p) (hU : KonigIndependent U) : KonigIndependent T :=
  ⟨fun h=>hU.1 (derives_replace hTU h),fun h=>hU.2 (derives_replace hTU h)⟩

theorem konig_independent_axiom_subset {T U : Theory}
    (hTU : ∀ p,T p→U p) (hU : KonigIndependent U) : KonigIndependent T :=
  konig_independent_proof_subset (fun p h=>.axiomOf (hTU p h)) hU

theorem konig_anchored_union_independent (p : Nat) [Fact p.Prime] :
    KonigIndependent (anchoredProperUnion p) :=
  konig_independent_proof_subset (anchoredProperUnion_axiom_subpower p) (actual_konig_every_prime_independent p)

theorem konig_anchored_stage_independent (p a d : Nat) [Fact p.Prime] (ha:0<a) (had:a<d) :
    KonigIndependent (anchoredStage p a d) :=
  konig_independent_axiom_subset (anchoredStage_in_union p a d ha had) (konig_anchored_union_independent p)

theorem konig_bare_stage_independent (a d : Nat) (ha:0<a) (had:a<d) :
    KonigIndependent (interpreterStage a d) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply konig_independent_axiom_subset _ (konig_anchored_stage_independent 2 a d ha had)
  intro p hp
  rcases hp with h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem konig_V0_independent : KonigIndependent V0.Axiom := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact konig_independent_axiom_subset (fun z hz=>show theory 2 subpowerGuards z from Or.inl hz)
    (actual_konig_every_prime_independent 2)

#print axioms actual_konig_every_prime_independent
#print axioms konig_independent_proof_subset
#print axioms konig_independent_axiom_subset
#print axioms konig_anchored_union_independent
#print axioms konig_anchored_stage_independent
#print axioms konig_bare_stage_independent
#print axioms konig_V0_independent
end
end PaperIII.GraphCert
