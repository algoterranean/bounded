import PaperIICanonicalClockFormed
import PaperIICanonicalOneHotNative
import PaperIIPCMFlattenFull
import PaperIISourceNativeBounded
/-! Actual native variable-degree clock generation, using the one
remaining formed recursion compiler for capped power. Unary cap is
charged, each row is one-hot even for the edge case tau=0, and no
uncapped huge power is constructed. -/
set_option maxHeartbeats 250000
namespace ATG.PaperII.CanonicalClockNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordSlices
open PCMParamFinishCore SourceNativeBounded PCMWordCompFull
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open SourceNativeEnv SourceUniformFormation SourceRecRemaining
noncomputable section

def cappedInput (w:Word):Word:=mark (pairRaw (right w) (left w))
theorem cappedInput_rep:WRep cappedInput:=
  wordComp mark _ PCMMarker.marker_rep (PCMPairFull.pair _ _ PCMRight.right_rep PCMLeft.left_rep)
def capFromCtx (w:Word):Word:=nth 1 (left w)
theorem capFromCtx_rep:WRep capFromCtx:=wordComp _ left (nth_rep 1) PCMLeft.left_rep

theorem argExact (b τ:Nat):
    encodeEnv (CanonicalClockFormed.arg b τ)=ConePack.encode [U b,U τ] :=by
  unfold encodeEnv CanonicalClockFormed.arg
  rfl

theorem cappedInput_exact (b τ i:Nat):
    cappedInput (pairRaw (ConePack.encode [U b,U τ]) (U i))=
      encodeEnv (extend i (CanonicalClockFormed.arg b τ)) :=by
  rw [←argExact]
  simpa [cappedInput,left_pair,right_pair,U,extendRaw] using
    (extend_raw_exact (CanonicalClockFormed.arg b τ) i)

theorem capFromCtx_exact (b τ i:Nat):capFromCtx (pairRaw (ConePack.encode [U b,U τ]) (U i))=U τ:=by
  unfold capFromCtx
  rw [left_pair,nth_encode _ _ (by simp)]
  rfl

def row (f:Word→Word) (w:Word):Word:=oneHotWord (pairRaw (capFromCtx w) (f (cappedInput w)))
theorem row_rep (f:Word→Word) (hf:WRep f):WRep (row f):=
  wordComp oneHotWord _ oneHotWord_rep (PCMPairFull.pair _ _ capFromCtx_rep (wordComp f cappedInput hf cappedInput_rep))

theorem row_exact (f:Word→Word)
    (hf:∀ a,f (encodeEnv a)=encodeCar .str ((realizeCode CanonicalClockFormed.clockCode).run a))
    (b τ i:Nat):row f (pairRaw (ConePack.encode [U b,U τ]) (U i))=oneHot (τ+1) (PaperI.capped b τ i):=by
  unfold row
  rw [capFromCtx_exact,cappedInput_exact,hf]
  change oneHotWord (pairRaw (U τ) ((realizeCode CanonicalClockFormed.clockCode).run (extend i (CanonicalClockFormed.arg b τ))).val)=_
  rw [CanonicalClockFormed.clockCode_exact]
  exact oneHotWord_exact _ _

def tableInput (w:Word):Word:=pairRaw (packFields [nth 0,nth 1] w) (nth 2 w)
theorem tableInput_rep:WRep tableInput:=by
  have hp:WRep (packFields [nth 0,nth 1]):=by
    apply packFields_rep
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> apply nth_rep
  exact PCMPairFull.pair _ _ hp (nth_rep 2)
def clock (f:Word→Word) (w:Word):Word:=mark (PCMFlattenFull.flatten (paramTable (row f) (tableInput w)))
theorem clock_rep (f:Word→Word) (hf:WRep f):WRep (clock f):=
  wordComp mark _ PCMMarker.marker_rep (wordComp PCMFlattenFull.flatten _ PCMFlattenFull.flatten_rep
    (wordComp _ tableInput (PCMParamTable.table (row f) (row_rep f hf)) tableInput_rep))

theorem clock_exact (f:Word→Word)
    (hf:∀ a,f (encodeEnv a)=encodeCar .str ((realizeCode CanonicalClockFormed.clockCode).run a))
    (b τ d:Nat):clock f (ConePack.encode [U b,U τ,U d])=CanonicalRecords.clockWord b τ d:=by
  have hi:tableInput (ConePack.encode [U b,U τ,U d])=pairRaw (ConePack.encode [U b,U τ]) (U d):=by
    unfold tableInput packFields
    simp only [List.map_cons,List.map_nil]
    rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
    rfl
  rw [clock,hi,paramTable,left_pair,right_pair,PCMFlattenFull.flatten_encoded]
  simp only [U,List.length_replicate]
  change mark (((List.range (d+1)).map _).flatten)=_
  unfold CanonicalRecords.clockWord packClock clockCodec
  have he:((List.range (d+1)).map (fun i=>row f (pairRaw (ConePack.encode [U b,U τ]) (PCMTablesUnaryGrow.unary i))))=
      ((List.range (d+1)).map (oneHot (τ+1) ∘ PaperI.capped b τ)) :=by
    apply List.map_congr_left
    intro i hi
    exact row_exact f hf b τ i
  change mark (((List.range (d+1)).map (fun i=>row f (pairRaw (ConePack.encode [U b,U τ]) (PCMTablesUnaryGrow.unary i)))).flatten)=_
  rw [he]
  apply congrArg mark
  rw [PCMCodecTotal.list_concat _ _ _ (by simp)]
  simp [bitsCodec,List.map_map,Function.comp_def]

theorem clock_from_formed_recursion (hr:UniformRecursion):
    ∃ f:Word→Word,WRep f ∧ ∀ b τ d, f (ConePack.encode [U b,U τ,U d])=CanonicalRecords.clockWord b τ d :=by
  obtain ⟨f,hf,he⟩:=code_uniform (kernels hr) CanonicalClockFormed.clockCode
  exact ⟨clock f,clock_rep f hf,clock_exact f he⟩

#print axioms oneHotWord_rep
#print axioms oneHotWord_exact
#print axioms row_exact
#print axioms clock_rep
#print axioms clock_exact
#print axioms clock_from_formed_recursion
end
end ATG.PaperII.CanonicalClockNative
