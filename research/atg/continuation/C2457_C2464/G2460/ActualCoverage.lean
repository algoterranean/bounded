import GuardedData
import DataFields
import ActualResidual2461

namespace ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443 BatchRuntime2449
open PCMEnum PCMKernelClosure
open PaperI.Native
open ATG.PaperII.RawGuard2461

theorem actualDataCompiler (r : Routine) : DataCompiler r := by
  obtain ⟨f,hf,he⟩:=residual_native_legal
  let K : GuardedData := {
    rows:=dataRows
    rows_rep:=dataRows_rep
    rows_exact:=dataRows_exact
    empty:=dataEmpty
    empty_rep:=dataEmpty_rep
    empty_exact:=dataEmpty_exact
    resid:= fun w=>f (dataNegative w)
    resid_rep:=PCMWordCompFull.wordComp _ _ hf dataNegative_rep
    resid_exact:= by
      intro m a b h
      rw [dataNegative_exact]
      exact he _ (rowCheck_negativeLegal _ _ h)
    receipt:=dataReceipt
    receipt_rep:=dataReceipt_rep
    receipt_exact:=dataReceipt_exact
  }
  exact guardedDataCompiler r K

theorem actualFixedPairCompiler (r : Routine) : FixedPairCompiler r :=
  fixedPair_of_data r (actualDataCompiler r)

theorem actual_manuscript_coverage (r : Routine)
    (br : BRCP (nativeChecker r) legalGenerator concretePack unaryP) :
    ∃ U : Ultrafilter Nat,
      BatchModel.Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ i, ∃ j, (PCMFiniteModel.asLarge U).mem
        (fun m=>ValidPack (nativeChecker r) m (legalGenerator i m) (concretePack j m)) :=
  manuscript_coverage r (actualFixedPairCompiler r) br

#print axioms actualDataCompiler
#print axioms actualFixedPairCompiler
#print axioms actual_manuscript_coverage
end ATG.PaperII.BatchRegion2460
