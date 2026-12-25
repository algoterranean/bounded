import PaperIIIGraphHallCountermodel
import PaperIIIGraphHallStandard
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

def HallIndependent (T : Theory) : Prop :=
  ∀ b : Bool,¬Provable T (hallFormula b)∧¬Provable T (.not (hallFormula b))

theorem actual_hall_every_prime_independent (p : Nat) [Fact p.Prime] :
    HallIndependent (theory p subpowerGuards) := by
  intro b
  refine ⟨?_,?_⟩
  · by_cases hp:p=2
    · letI:Fact (Nat.Prime 3):=⟨by decide⟩
      exact hall_nonproof p 3 (by omega) b
    · letI:Fact (Nat.Prime 2):=⟨by decide⟩
      exact hall_nonproof p 2 hp b
  · let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
    let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ (std_satisfies_theory p (Fact.out:Nat.Prime p).pos subpowerGuards)
      n s (fun h=>h (standard_hall_literal b n s))

theorem hall_independent_proof_subset {T U : Theory}
    (hTU : ∀ p,T p→Provable U p) (hU : HallIndependent U) : HallIndependent T :=
  fun b=>⟨fun h=>(hU b).1 (derives_replace hTU h),fun h=>(hU b).2 (derives_replace hTU h)⟩

theorem hall_independent_axiom_subset {T U : Theory}
    (hTU : ∀ p,T p→U p) (hU : HallIndependent U) : HallIndependent T :=
  hall_independent_proof_subset (fun p h=>.axiomOf (hTU p h)) hU

theorem hall_anchored_union_independent (p : Nat) [Fact p.Prime] :
    HallIndependent (anchoredProperUnion p) :=
  hall_independent_proof_subset (anchoredProperUnion_axiom_subpower p) (actual_hall_every_prime_independent p)

theorem hall_anchored_stage_independent (p a d : Nat) [Fact p.Prime] (ha:0<a) (had:a<d) :
    HallIndependent (anchoredStage p a d) :=
  hall_independent_axiom_subset (anchoredStage_in_union p a d ha had) (hall_anchored_union_independent p)

theorem hall_bare_stage_independent (a d : Nat) (ha:0<a) (had:a<d) :
    HallIndependent (interpreterStage a d) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply hall_independent_axiom_subset _ (hall_anchored_stage_independent 2 a d ha had)
  intro p hp
  rcases hp with h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem hall_V0_independent : HallIndependent V0.Axiom := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact hall_independent_axiom_subset (fun z hz=>show theory 2 subpowerGuards z from Or.inl hz)
    (actual_hall_every_prime_independent 2)

#print axioms actual_graph_hall_joint_countermodel
#print axioms actual_hall_every_prime_independent
#print axioms hall_independent_proof_subset
#print axioms hall_independent_axiom_subset
#print axioms hall_anchored_union_independent
#print axioms hall_anchored_stage_independent
#print axioms hall_bare_stage_independent
#print axioms hall_V0_independent
end
end PaperIII.GraphCert
