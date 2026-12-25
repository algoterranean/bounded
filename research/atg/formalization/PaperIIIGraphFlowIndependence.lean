import PaperIIIGraphFlowCountermodel
import PaperIIIGraphFlowStandard
import GuardedSubpowerWholeTheory
import PaperIOrdinaryInterpreterTransfer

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

def FlowIndependent (T : Theory) : Prop :=
  ∀ b : Bool,¬Provable T ((if b then flowAugFormula else flowMaxFormula))∧¬Provable T (.not ((if b then flowAugFormula else flowMaxFormula)))

theorem actual_flow_every_prime_independent (p : Nat) [Fact p.Prime] :
    FlowIndependent (theory p subpowerGuards) := by
  intro b
  refine ⟨?_,?_⟩
  · by_cases hp:p=2
    · letI:Fact (Nat.Prime 3):=⟨by decide⟩
      exact flow_nonproof p 3 (by omega) b
    · letI:Fact (Nat.Prime 2):=⟨by decide⟩
      exact flow_nonproof p 2 hp b
  · let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
    let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ (std_satisfies_theory p (Fact.out:Nat.Prime p).pos subpowerGuards)
      n s (fun h=>h (standard_flow_literal b n s))

theorem flow_independent_proof_subset {T U : Theory}
    (hTU : ∀ p,T p→Provable U p) (hU : FlowIndependent U) : FlowIndependent T :=
  fun b=>⟨fun h=>(hU b).1 (derives_replace hTU h),fun h=>(hU b).2 (derives_replace hTU h)⟩

theorem flow_independent_axiom_subset {T U : Theory}
    (hTU : ∀ p,T p→U p) (hU : FlowIndependent U) : FlowIndependent T :=
  flow_independent_proof_subset (fun p h=>.axiomOf (hTU p h)) hU

theorem flow_anchored_union_independent (p : Nat) [Fact p.Prime] :
    FlowIndependent (anchoredProperUnion p) :=
  flow_independent_proof_subset (anchoredProperUnion_axiom_subpower p) (actual_flow_every_prime_independent p)

theorem flow_anchored_stage_independent (p a d : Nat) [Fact p.Prime] (ha:0<a) (had:a<d) :
    FlowIndependent (anchoredStage p a d) :=
  flow_independent_axiom_subset (anchoredStage_in_union p a d ha had) (flow_anchored_union_independent p)

theorem flow_bare_stage_independent (a d : Nat) (ha:0<a) (had:a<d) :
    FlowIndependent (interpreterStage a d) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply flow_independent_axiom_subset _ (flow_anchored_stage_independent 2 a d ha had)
  intro p hp
  rcases hp with h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem flow_V0_independent : FlowIndependent V0.Axiom := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact flow_independent_axiom_subset (fun z hz=>show theory 2 subpowerGuards z from Or.inl hz)
    (actual_flow_every_prime_independent 2)

#print axioms actual_flow_every_prime_independent
#print axioms flow_independent_proof_subset
#print axioms flow_independent_axiom_subset
#print axioms flow_anchored_union_independent
#print axioms flow_anchored_stage_independent
#print axioms flow_bare_stage_independent
#print axioms flow_V0_independent
end
end PaperIII.GraphCert
