import PaperIIControllerNegativeSerialize1067
import PaperIIControllerStageCompile1067

/-! The actual negative stage code can be generated uniformly once
the timed source wrapper table has its actual serializer. No extra
noncomputable candidate choice, scheduling or negative descriptor
compiler premise survives. -/
set_option maxHeartbeats 600000
namespace ATG.PaperII.ControllerNegativeKernel1067
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull ConePack Loader ControllerWordOps ControllerSourceAtFinish
open ControllerStageCompile1067
open PCMLiteralLanes1066
open PCMControllerCandidate1066 (literalStageInput)
open PCMCanonicalLaneLCC PCMCanonicalLaneProblem PCMLCCSourceBridge
open SourceVirtualInput (Search)
open CanonicalClockNative (U)
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

def indexR (w:Word):Word:=
  nth 0 (PCMNativeUnpair1065.encoded (Nat.unpair (nth 1 w).length).1 (Nat.unpair (nth 1 w).length).2)
theorem indexR_rep:WRep indexR:=by
  have h:=wordComp (fun z:Word=>PCMNativeUnpair1065.encoded (Nat.unpair z.length).1 (Nat.unpair z.length).2)
    (nth 1) PCMNativeUnpair1065.unpair_native (nth_rep 1)
  exact wordComp (nth 0) _ (nth_rep 0) h
theorem indexR_exact (p:Nat×Nat)(x:Word):
    indexR (literalStageInput p x)=U (Nat.unpair p.2).1:=by
  have h:nth 1 (literalStageInput p x)=U p.2:=nth_encode _ _ (by simp)
  rw [indexR,h]
  simp only [U,List.length_replicate]
  exact nth_encode _ _ (by simp)
def negativeArg (f:WF):WF:=packFields [sourceH f,nth 2,indexR]
theorem negativeArg_rep (f:WF)(hf:WRep f):WRep (negativeArg f):=by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact sourceH_rep f hf
  · exact nth_rep _
  · exact indexR_rep
theorem negativeArg_exact (f:WF)(he:PreExact f)(p:Nat×Nat)(x:Word):
    negativeArg f (literalStageInput p x)=ControllerNegativeSerialize1067.negativeInput
      (laneH p.2) x (Nat.unpair p.2).1:=by
  simp only [negativeArg,packFields,List.map_cons,List.map_nil,sourceH_exact _ he,indexR_exact]
  rw [show nth 2 (literalStageInput p x)=x from nth_encode _ _ (by simp)]
  rfl
def emit (P:Search)(f:WF)(w:Word):Word:=ControllerNegativeSerialize1067.negative P (negativeArg f w)
theorem emit_rep (P:Search)(f:WF)(hf:WRep f):WRep (emit P f):=
  wordComp (ControllerNegativeSerialize1067.negative P) (negativeArg f)
    (ControllerNegativeSerialize1067.negative_rep P) (negativeArg_rep _ hf)
theorem emit_exact (P:Search)(f:WF)(he:PreExact f)(p:Nat×Nat)(x:Word):
    emit P f (literalStageInput p x)=markedCode .decision
      (PCMRawFrameRegenerate.negativeCode P (Nat.unpair p.2).1 (laneH p.2) x):=by
  rw [emit,negativeArg_exact _ he,ControllerNegativeSerialize1067.negative_exact]
theorem true_rep:BRep (fun _=>true):=by
  have h:=PCMBooleanComp.boolComp (PCMRecordLocal.eqConst []) (fun _=>[])
    (PCMRecordLocal.eqConst_rep []) (ProducerBasic.const_rep [])
  simpa [PCMRecordLocal.eqConst] using h

theorem kernel_of_actual_lanes (P:Search)(N:LiteralLanes)
    (hc:∀ p x,(N.R p).negativeCode x=PCMRawFrameRegenerate.negativeCode P
      (Nat.unpair p.2).1 (laneH p.2) x)
    (f:WF)(hf:WRep f)(he:PreExact f):Nonempty (NegativeKernel N):=by
  refine ⟨⟨fun _=>true,emit P f,true_rep,emit_rep P f hf,?_,?_⟩⟩
  · intro m p _
    rw [emit_exact _ _ he,hc]
  · intro p
    exact ⟨0,by simp⟩
theorem literal_pre_and_lanes (pcm:PCM V FP PS H PC)
    (P:Search)(N:LiteralLanes)
    (hc:∀ p x,(N.R p).negativeCode x=PCMRawFrameRegenerate.negativeCode P
      (Nat.unpair p.2).1 (laneH p.2) x)
    (f:WF)(hf:WRep f)(he:PreExact f)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)):=by
  obtain ⟨K⟩:=kernel_of_actual_lanes P N hc f hf he
  exact literal_of_serializers pcm f hf he N K hn

#print axioms indexR_rep
#print axioms indexR_exact
#print axioms negativeArg_rep
#print axioms negativeArg_exact
#print axioms emit_rep
#print axioms emit_exact
#print axioms kernel_of_actual_lanes
#print axioms literal_pre_and_lanes
end ATG.PaperII.ControllerNegativeKernel1067
