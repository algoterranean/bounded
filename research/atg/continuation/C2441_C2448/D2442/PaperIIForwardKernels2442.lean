import PaperIIForwardStages2442
import PaperIISourceUniformFormation
import PaperIIExactSourceTransfer2434

/-! Actual code-to-native realizer transfer, with the single remaining
historical native kernel record as interface. -/
namespace ATG.PaperII.ForwardKernels2442
open ATG.PaperII.ForwardStages2442 ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.BinaryCNCompiler1071 ATG.PaperII.BinaryCNBase1071
open ATG.PaperII.SourceUniformFormation ATG.PaperII.SourceNativeEnv
open ATG.PaperII.PCMKernelClosure ATG.BinaryPVFormation
noncomputable section

theorem nativeCodeRealizer_of_kernels (K : UniformKernels) : NativeCodeRealizer := by
  intro n c
  obtain ⟨d,hd⟩:=code_compile actual_mul actual_notation c
  obtain ⟨f,hf,he⟩:=code_uniform K d
  refine ⟨f,hf,fun x=>?_⟩
  change f (encodeEnv (args x))=(evalCode c x).bits
  rw [he]
  exact hd x

#print axioms nativeCodeRealizer_of_kernels
end
end ATG.PaperII.ForwardKernels2442
