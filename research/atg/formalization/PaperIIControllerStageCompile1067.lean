import PaperIIControllerNormalizeTable1067
import PaperIIControllerSourceAtFinish
import PaperIIPCMControllerCandidate1066

/-! Actual native stage compiler: from the literal source descriptions
and negative decision code, emit the exact generator, positive verifier
and negative checker stage record. The positive checker is the actual
normalized witness source followed by the genuine constant verifier. -/
set_option maxHeartbeats 650000
namespace ATG.PaperII.ControllerStageCompile1067
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull ConePack Loader
open ControllerWordOps ControllerSourceAtFinish
open PCMLiteralLanes1066
open PCMControllerCandidate1066 (literalStageInput StageKernel candidate_of_stageKernel actualStage)
open PCMCanonicalLaneProblem PCMCanonicalLaneLCC PCMLCCSourceBridge
open ControllerFoldNative
open CanonicalClockNative (U)
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

def pos :WF:=ControllerStageNative.link ControllerNormalizeTable1067.serialize
  (ControllerStageNative.literal DynamicVerifier.code) (num 0) (num 0)
theorem pos_rep:WRep pos:=
  ControllerStageNative.link_rep _ _ _ _ ControllerNormalizeTable1067.serialize_rep
    (ControllerStageNative.literal_rep _) (num_rep _) (num_rep _)
theorem pos_exact (H:Code)(x:Word)(hh:Legal .search H):
    pos (ControllerNormalizeAddress1067.ctx H x)=markedCode .decision (DynamicPositive.code H x):=by
  unfold pos DynamicPositive.code
  apply ControllerStageNative.link_exact
  · exact ControllerNormalizeTable1067.serialize_exact H x hh
  · rfl
  · rfl
  · rfl
  · exact NormalizedSearch.code_legal H x hh
  · exact DynamicVerifier.code_legal
  · omega
  · omega

def tripleInput (G H R:Code)(x:Word):Word:=
  encode [markedCode .search G,markedCode .search H,markedCode .decision R,x]
def generatorArg:WF:=packFields [nth 0,nth 3]
def positiveArg:WF:=packFields [nth 1,nth 3]
theorem args_rep (j:Nat):WRep (packFields [nth j,nth 3]):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> exact nth_rep _
def generator (w:Word):Word:=ControllerNormalizeTable1067.serialize (generatorArg w)
def positive (w:Word):Word:=pos (positiveArg w)
theorem generator_rep:WRep generator:=
  wordComp ControllerNormalizeTable1067.serialize generatorArg ControllerNormalizeTable1067.serialize_rep (args_rep 0)
theorem positive_rep:WRep positive:=wordComp pos positiveArg pos_rep (args_rep 1)
def triple:WF:=packFields [generator,positive,nth 2]
theorem triple_rep:WRep triple:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact generator_rep
  · exact positive_rep
  · exact nth_rep _
theorem arguments_exact (G H R:Code)(x:Word):
    generatorArg (tripleInput G H R x)=ControllerNormalizeAddress1067.ctx G x ∧
    positiveArg (tripleInput G H R x)=ControllerNormalizeAddress1067.ctx H x ∧
    nth 2 (tripleInput G H R x)=markedCode .decision R:=by
  let w:=tripleInput G H R x
  have h0:nth 0 w=markedCode .search G:=nth_encode _ _ (by simp)
  have h1:nth 1 w=markedCode .search H:=nth_encode _ _ (by simp)
  have h2:nth 2 w=markedCode .decision R:=nth_encode _ _ (by simp)
  have h3:nth 3 w=x:=nth_encode _ _ (by simp)
  refine ⟨?_,?_,h2⟩
  · change encode [nth 0 w,nth 3 w]=_
    rw [h0,h3]
    rfl
  · change encode [nth 1 w,nth 3 w]=_
    rw [h1,h3]
    rfl
theorem triple_exact (G H R:Code)(x:Word)(hg:Legal .search G)(hh:Legal .search H):
    triple (tripleInput G H R x)=stageWord (DynamicPositive.stage G H R x):=by
  obtain ⟨hG,hH,hR⟩:=arguments_exact G H R x
  simp only [triple,packFields,List.map_cons,List.map_nil,generator,positive,hG,hH,hR,
    ControllerNormalizeTable1067.serialize_exact _ _ hg,pos_exact _ _ hh]
  rfl

/-! The only remaining machine-table ingredients are the exact
preSpec wrapper serializer and actual specialized negative code.
The existing exact sourceAt descriptor normalization takes care of
ordinary indexed sources, fallbacks and marker stripping. -/
structure NegativeKernel (N:LiteralLanes) where
  ready:Word→Bool
  output:WF
  ready_rep:BRep ready
  output_rep:WRep output
  exact:∀ m p,ready (literalStageInput p (physical m))=true→
    output (literalStageInput p (physical m))=markedCode .decision ((N.R p).negativeCode (physical m))
  eventual:∀ p,∃ M,∀ m≥M,ready (literalStageInput p (physical m))=true

def indexH (w:Word):Word:=
  nth 1 (PCMNativeUnpair1065.encoded (Nat.unpair (nth 1 w).length).1 (Nat.unpair (nth 1 w).length).2)
theorem indexH_rep:WRep indexH:=by
  have h:=wordComp (fun z:Word=>PCMNativeUnpair1065.encoded (Nat.unpair z.length).1 (Nat.unpair z.length).2)
    (nth 1) PCMNativeUnpair1065.unpair_native (nth_rep 1)
  exact wordComp (nth 1) _ (nth_rep 1) h
theorem indexH_exact (p:Nat×Nat)(x:Word):
    indexH (literalStageInput p x)=U (Nat.unpair p.2).2:=by
  have h:nth 1 (literalStageInput p x)=U p.2:=nth_encode _ _ (by simp)
  rw [indexH,h]
  simp only [U,List.length_replicate]
  exact nth_encode _ _ (by simp)
def sourceG (f:WF)(w:Word):Word:=sourceCode f (nth 0 w)
def sourceH (f:WF)(w:Word):Word:=sourceCode f (indexH w)
theorem sourceG_rep (f:WF)(hf:WRep f):WRep (sourceG f):=
  wordComp (sourceCode f) (nth 0) (sourceCode_rep f hf) (nth_rep 0)
theorem sourceH_rep (f:WF)(hf:WRep f):WRep (sourceH f):=
  wordComp (sourceCode f) indexH (sourceCode_rep f hf) indexH_rep
theorem sourceG_exact (f:WF)(he:PreExact f)(p:Nat×Nat)(x:Word):
    sourceG f (literalStageInput p x)=markedCode .search (familyAt p.1).code:=by
  rw [sourceG,show nth 0 (literalStageInput p x)=U p.1 from nth_encode _ _ (by simp)]
  exact sourceCode_exact f he p.1
theorem sourceH_exact (f:WF)(he:PreExact f)(p:Nat×Nat)(x:Word):
    sourceH f (literalStageInput p x)=markedCode .search (laneH p.2).code:=by
  rw [sourceH,indexH_exact]
  exact sourceCode_exact f he (Nat.unpair p.2).2

def tripleArg (f:WF) (N:LiteralLanes)(K:NegativeKernel N):WF:=
  packFields [sourceG f,sourceH f,K.output,nth 2]
theorem tripleArg_rep (f:WF)(hf:WRep f)(N:LiteralLanes)(K:NegativeKernel N):WRep (tripleArg f N K):=by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact sourceG_rep f hf
  · exact sourceH_rep f hf
  · exact K.output_rep
  · exact nth_rep _
theorem tripleArg_exact (f:WF)(he:PreExact f)(N:LiteralLanes)(K:NegativeKernel N)
    (m:Nat)(p:Nat×Nat)(h:K.ready (literalStageInput p (physical m))=true):
    tripleArg f N K (literalStageInput p (physical m))=
      tripleInput (familyAt p.1).code (laneH p.2).code ((N.R p).negativeCode (physical m)) (physical m):=by
  simp only [tripleArg,packFields,List.map_cons,List.map_nil,sourceG_exact _ he,sourceH_exact _ he,
    K.exact _ _ h]
  rw [show nth 2 (literalStageInput p (physical m))=physical m from nth_encode _ _ (by simp)]
  rfl

theorem stageKernel (f:WF)(hf:WRep f)(he:PreExact f)(N:LiteralLanes)(K:NegativeKernel N):
    Nonempty (StageKernel N):=by
  refine ⟨⟨K.ready,fun w=>triple (tripleArg f N K w),K.ready_rep,
    wordComp triple (tripleArg f N K) triple_rep (tripleArg_rep f hf N K),?_,K.eventual⟩⟩
  intro m p h
  change triple (tripleArg f N K (literalStageInput p (physical m)))=_
  rw [tripleArg_exact f he N K m p h,triple_exact _ _ _ _ (familyAt p.1).legal (laneH p.2).legal]
  rfl

theorem literal_of_serializers (pcm:PCM V FP PS H PC)
    (f:WF)(hf:WRep f)(he:PreExact f)(N:LiteralLanes)(K:NegativeKernel N)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)):=by
  obtain ⟨S⟩:=stageKernel f hf he N K
  obtain ⟨A⟩:=candidate_of_stageKernel N S
  exact PCMLiteralLanes1066.literal_candidate pcm N A hn

#print axioms pos_rep
#print axioms pos_exact
#print axioms triple_rep
#print axioms triple_exact
#print axioms indexH_rep
#print axioms indexH_exact
#print axioms sourceG_exact
#print axioms sourceH_exact
#print axioms tripleArg_rep
#print axioms tripleArg_exact
#print axioms stageKernel
#print axioms literal_of_serializers
end ATG.PaperII.ControllerStageCompile1067
