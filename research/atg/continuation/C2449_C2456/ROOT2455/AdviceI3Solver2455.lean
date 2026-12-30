import AdviceI3Physical2447
import FinalCook

/-! I3/U2 reduction with genuine fixed Cook discharged. The only
outstanding interface is the actual BRCP→NativeSolverData construction,
not any induction axiom or SAT matrix compilation. -/
namespace ATG.AdviceNative2431
open ATG.SevenNativeTheory2423 ATG.BinaryPVLiteralGrammar
open ATG.PaperII.ExactSourceTransfer2434
open PNP.Complexity PaperI.OrdinaryVerifier

theorem U2_of_native_solver (U : Ultrafilter Nat) (D : NativeSolverData U) :
    ¬ProvableWith S2PlusExtra (.not BinaryTDec) :=
  U2_literal_same_solver U D (G2452.actualFixedCook U D)

theorem I3_of_native_solver (U : Ultrafilter Nat) (D : NativeSolverData U) (hne : PneqNP) :
    ¬ProvableWith S2PlusExtra BinaryTDec ∧
      ¬ProvableWith S2PlusExtra (.not BinaryTDec) :=
  I3_physical_and_cook U D (G2452.actualFixedCook U D) hne

#print axioms U2_of_native_solver
#print axioms I3_of_native_solver
end ATG.AdviceNative2431
