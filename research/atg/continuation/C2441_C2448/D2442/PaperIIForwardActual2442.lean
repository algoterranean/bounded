import PaperIIForwardKernels2442
import PaperIIActualTrim2442
import PaperIISourceNativeTrim
import PaperIISourceCNComplete
import PaperIIExactSourceTransfer2434

/-! Complete formed→ordinary NP compiler, with both real native
machine implementation interfaces discharged by the archived code
compiler. This file imports no reverse NP compiler assumption. -/
namespace ATG.PaperII.ForwardActual2442
open ATG.C2430 ATG.PaperII.ForwardStages2442 ATG.PaperII.ForwardKernels2442
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.BinaryCNCompiler1071 ATG.PaperII.BinaryCNBase1071
open ATG.PaperII.SourceCNComplete ATG.PaperII.SourceUniformFormation
open ATG.PaperII.SourceNativeEnv ATG.PaperII.SourceNativeTrim
open ATG.PaperII.PCMKernelClosure
open ATG.BinaryPVFormation ATG.CanonicalStrings
open ATG.PaperII.ConePack
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem actual_trim_rep : WRep trim :=
  ATG.PaperII.ActualTrim2442.actual_trim_rep

theorem nativeCodeRealizer_actual : NativeCodeRealizer :=
  nativeCodeRealizer_of_kernels nativeKernels

theorem formed_to_ordinary_sound {n : Nat} (P : Args n→Prop) :
    FormedNP P → TupleNP P :=
  ForwardStages2442.formed_to_ordinary_sound nativeCodeRealizer_actual actual_trim_rep P

#print axioms actual_trim_rep
#print axioms nativeCodeRealizer_actual
#print axioms formed_to_ordinary_sound
end
end ATG.PaperII.ForwardActual2442
