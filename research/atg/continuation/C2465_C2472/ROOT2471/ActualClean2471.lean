import CleanBridge2471
import GridAll2469

/-! Complete actual native WRep -> ordinary polynomial-time clean
word transducer. All stages including the grid output relocation and
marker cleanup are physical finite machines. -/
namespace ATG.PaperII.SearchShadow2463
open PaperI.Native
open ATG.PaperII.GridExtract2469 (machine grid_extract outBits)
open PNP.TM PNP.Complexity
open PCMKernelClosure
noncomputable section
set_option maxHeartbeats 1500000

def gridBudget2471 : Polynomial:=[4,53,24]

theorem gridBudget_exact2471 (C:Nat):
    gridBudget2471.eval C=C*(24*C+40)+13*C+4:=by
  simp [gridBudget2471,PNP.Complexity.Polynomial.eval]
  ring

theorem actual_grid_extractor2471 : GridExtractor machine gridBudget2471 :=by
  intro cols w h
  rw [gridBudget_exact2471]
  apply grid_extract cols w
  exact h

theorem nativeClean2471 (f:Word→Word)(hf:WRep f):CleanPolyTimeFunction f:=
  wrep_clean_of_grid machine gridBudget2471 actual_grid_extractor2471 f hf

#print axioms actual_grid_extractor2471
#print axioms nativeClean2471
end
end ATG.PaperII.SearchShadow2463
