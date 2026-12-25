import PaperIIPCMTotalSerial
import PaperIIPCMRemaining1049

/-! Unrestricted native pair kernel. The normalized source for f is
used twice: actual delayed unary header+delimiter and actual delayed
logical field f (discarding only its own final marker). A separately
normalized source for g emits its logical field with the single final
marker. Verified ordinary serial concatenation and physical reset
compose the three actual native phases, preserving all appended bits.
The raw field layout is exactly RawParser.pairEncode. -/
namespace ATG.PaperII.PCMPairFull
open PaperI.Native PCMKernelClosure
open PCMNormalizeSearch (TotalRaw)

theorem pair_raw (a b : Word) :
    pairRaw a b=PCMPairTransforms.header a++a++b := by
  simp [pairRaw,RawParser.pairEncode,PCMPairTransforms.header,unmark]

theorem pair (f g : Word→Word) (hf:WRep f) (hg:WRep g) :
    WRep (fun F=>pairRaw (f F) (g F)) := by
  have hh:TotalRaw (fun F=>PCMPairTransforms.header (f F)):=PCMPairTransforms.header_total f hf
  have hf':TotalRaw f:=PCMPairTransforms.field_total f hf
  have hg':TotalRaw (fun F=>mark (g F)):=PCMNormalizeSearch.normalize_WRep hg
  have h1:=PCMTotalSerial.append _ _ hh hf'
  have h2:=PCMTotalSerial.append _ _ h1 hg'
  have hr:TotalRaw (fun F=>mark (pairRaw (f F) (g F))):=by
    have h:(fun F=>mark (pairRaw (f F) (g F)))=(fun F=>(PCMPairTransforms.header (f F)++f F)++mark (g F)):=by
      funext F;rw [pair_raw];simp [mark,List.append_assoc]
    rw [h];exact h2
  exact PCMTotalSerial.to_WRep _ hr

#print axioms pair_raw
#print axioms pair
end ATG.PaperII.PCMPairFull
