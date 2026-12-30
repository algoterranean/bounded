import PhysicalPhases
import PaidSearchNative2466

namespace ATG.PaperII.BatchDynamic2468
open PCMKernelClosure PCMEnum
open ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451 (schedule Pair)
open PaperI.Native PNP.TM PNP.Complexity
open BatchRuntime2443 (sourceSeed)
open ATG.PaperII.NativeShadowRead2466

theorem actual_paidRunner :
    ∃ f : Word→Word, WRep f ∧ PaidRunner f := by
  obtain ⟨f,hf,he⟩:=actual_routine_search_paid
  refine ⟨f,hf,?_⟩
  intro r m
  simpa [List.length_replicate,sourceSeed] using he r (List.replicate m true)

theorem actual_phases_closed (r : Routine) :
    ∃ n,∃ M : TM n,∃ p q h s : Polynomial,
      (∀ m F ij ps,(RawParser.parse (mark F)).isSome=true →
        CleanOutputsWithin M (taggedEntry m F (ij::ps)) (taggedResult r m F ij ps)
          (liveBudget p q h s m F ij ps)) ∧
      (∀ m F,(RawParser.parse (mark F)).isSome=false →
        CleanOutputsWithin M (taggedEntry m F (schedule m)) (taggedAnswer false)
          (badBudget p q h s m F)) := by
  obtain ⟨f,hf,he⟩:=actual_paidRunner
  exact actual_phases r f hf he

#print axioms actual_paidRunner
#print axioms actual_phases_closed
end ATG.PaperII.BatchDynamic2468
