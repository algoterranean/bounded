import PaperIISourceRecRemaining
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

def U (n:Nat):Word:=List.replicate n true
def hotWidth (w:Word):Word:=left w++[true]
theorem hotWidth_rep : WRep hotWidth:=
  ProducerClockFields.append_rep _ _ PCMLeft.left_rep (ProducerBasic.const_rep _)

def oneHotWord (w:Word):Word:=boundedMask eqPair hotWidth right w
theorem oneHotWord_rep : WRep oneHotWord:=
  boundedMask_rep _ _ _ PCMEquality.eq_rep hotWidth_rep PCMRight.right_rep

theorem unary_eq (a b:Nat): (U a==U b)=decide (a=b):=by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    simpa [U] using congrArg List.length h
  · rintro rfl
    rfl

theorem oneHotWord_exact (τ v:Nat): oneHotWord (pairRaw (U τ) (U v))=oneHot (τ+1) v :=by
  unfold oneHotWord
  rw [boundedMask_exact]
  simp only [hotWidth,left_pair,right_pair,List.length_append,U,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add]
  unfold oneHot
  apply List.map_congr_left
  intro i hi
  rw [eqPair,left_pair,right_pair]
  exact unary_eq i v


#print axioms oneHotWord_rep
#print axioms oneHotWord_exact
end
end ATG.PaperII.CanonicalClockNative
