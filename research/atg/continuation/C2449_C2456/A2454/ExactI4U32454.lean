import PhysicalCookAdapter2454
import PhysicalSelectorFamily2454
import PhysicalAdapter

/-! Exact manuscript I4/U3 acceptance over literal historical D_bin,
the actual native IO-US source model, and ordinary NP=coNP. -/
namespace ATG.PaperII.FormedStrictCook2454
open G2452 ATG.PhysicalRun2455 ATG.PhysicalVerifier2455
open ATG.PaperII.PhysicalSelectorFamily2454 ATG.C2438 ATG.C2430 G2444
open ATG.PaperII.NativeT2Assembly2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.SevenNativeTheory2423
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 1000000

theorem physicalBuilderMarked_actual : PhysicalBuilderMarked := by
  intro n W q hb
  obtain ⟨k,tm,width,time,hwidth,ha⟩:=actual_fixed_verifier W q hb
  let query : Term (n+1):=physicalQueryTerm tm width time
  let C := physicalCook_assemble W q tm width time query hwidth ha
    (physicalQueryTerm_exact tm width time)
    (fun x z h=>physical_project tm time (rawTuple x) (width.eval (rawTuple x).length) z h)
  refine ⟨C,?_⟩
  intro x
  change (evalTerm query x).bits≠[]
  rw [physicalQueryTerm_exact]
  simp [ATG.PaperII.encodeCNF]

theorem exact_general_strict_compiler : GeneralStrictCompiler :=
  generalStrictCompiler_of_formed (formed_builder_from_physical physicalBuilderMarked_actual)

/-- U3: assuming ordinary NP=coNP and IO-US, the exact conventional
P≠NP sentence is not provable in literal T2 plus true universal bounded
axioms. No implementation or model-existence premise is present. -/
theorem U3 (io:IOUS V FP H)(h:ConventionalNPCoNP):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_of_physical_builder io h physicalBuilderMarked_actual

/-- I4: assuming P≠NP, ordinary NP=coNP and IO-US, the exact
conventional P versus NP sentence is independent of literal T2 with
all true universal bounded axioms. -/
theorem I4 (io:IOUS V FP H)(h:ConventionalNPCoNP)(hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_of_physical_builder io h hne physicalBuilderMarked_actual

#print axioms physicalBuilderMarked_actual
#print axioms exact_general_strict_compiler
#print axioms U3
#print axioms I4
end
end ATG.PaperII.FormedStrictCook2454
