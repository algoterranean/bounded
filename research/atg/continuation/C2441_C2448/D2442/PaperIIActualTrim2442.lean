import PaperIITupleNativeStages2442
import PaperIISourceNativeTrim
import PaperIISourceNativeEnv

/-! Discharge the actual parser canonicalization interface with the
historical native reverse/trim program, and link its exact input
record to the archived CN uniform native encoding. -/
namespace ATG.PaperII.ActualTrim2442
open ATG.PaperII.TupleNativeStages2442 ATG.PaperII.SourceNativeTrim
open ATG.PaperII.SourceNativeEnv ATG.PaperII.BinaryCNBase1071
open ATG.PaperII.PCMKernelClosure
open ATG.CanonicalStrings ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open PaperI.Native PNP.Complexity PNP.Strings
noncomputable section

theorem actual_trim_rep : WRep trim := by
  have h := trimNative_rep
  have he : trimNative = trim := funext trimNative_exact
  rwa [he] at h

theorem actual_nativeInput_rep (n : Nat) : WRep (nativeInput n) :=
  nativeInput_rep actual_trim_rep n

theorem actual_nativeInput_exact (n : Nat) (w cert : Word) :
    nativeInput n (encodeSD w cert)=
      encodeEnv (args (push (decodeBits cert) (tupleDecode n w))) :=
  nativeInput_exact n w cert

#print axioms actual_trim_rep
#print axioms actual_nativeInput_rep
#print axioms actual_nativeInput_exact
end
end ATG.PaperII.ActualTrim2442
