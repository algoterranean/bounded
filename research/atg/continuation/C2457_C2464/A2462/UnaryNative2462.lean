import PaperIIBinaryCNCompiler1071
import PaperIIBinarySATFinal1071
import PaperIISourceCNComplete
import MarkedWord2438

namespace ATG.PaperII.UnaryNative2462
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.C2438
open ATG.PaperII.SourceCNComplete ATG.PaperII.SourceUniformFormation
open ATG.PaperII.SourceNativeEnv ATG.PaperII.PCMRecordCompose ATG.PaperII.PCMKernelClosure
open ATG.PaperII.BinaryCNCompiler1071 ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinarySATFinal1071
open PaperI.Native ATG.CanonicalStrings
set_option maxHeartbeats 500000

theorem markNum_bits (w:Word) : (markNum w).bits=mark w := by
  unfold markNum mark
  apply decode_canon_bits
  simp [Canon]

def unaryInput (w:Word):Word := ATG.PaperII.ConePack.encode [mark w]

theorem unaryInput_rep : WRep unaryInput := by
  change WRep (packFields [mark])
  apply packFields_rep
  intro f hf
  have he:f=mark := by simpa using hf
  rw [he]
  exact ATG.PaperII.PCMMarker.marker_rep

theorem unaryInput_exact (w:Word):
    unaryInput w=encodeEnv (args (fun _ : Fin 1=>markNum w)) := by
  simp [unaryInput,encodeEnv,args,encodeCar,markNum_bits,ATG.PaperII.BinaryCNBase1071.BitsArg]

theorem formed_unary_native (t:Term 1):
    ∃ f:Word→Word,WRep f ∧ ∀ w,f w=(evalTerm t (fun _=>markNum w)).bits := by
  obtain ⟨d,hd⟩:=code_compile actual_mul actual_notation (.compose t)
  obtain ⟨g,hg,he⟩:=code_uniform nativeKernels d
  refine ⟨g ∘ unaryInput,ATG.PaperII.PCMWordCompFull.wordComp g unaryInput hg unaryInput_rep,?_⟩
  intro w
  change g (unaryInput w)=_
  rw [unaryInput_exact,he]
  exact hd _

#print axioms formed_unary_native
end ATG.PaperII.UnaryNative2462
